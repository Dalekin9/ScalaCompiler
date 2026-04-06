/* This module implements a compiler from Kontix to Javix. */

package trac.transl

object Kontix2Javix {

  import trac._
  import trac.PrimOp._
  import trac.kontix.{AST=>S}
  import trac.javix.{AST=>T}
  import scala.collection.mutable.{Map => MMap, ListBuffer}

  var varMap = MMap[String, Int]()  // nom de variable → emplacement local
  var varCount = 0                   // prochain emplacement local libre
  var maxVarCount = 0                // nombre maximum de variables utilisées
  var labelMap = MMap[String, Int]() // nom de fonction/continuation → ID de label
  var labelCount = 1000              // les IDs de label commencent à 1000
  var ifCount = 0                    // compteur pour les label if/else
  var arrayVars = scala.collection.mutable.Set[String]()  // variables qui sont des tableaux

  def compile(progname: String, p: S.Program): T.Program = {
    // Réinitialisation de l'état
    varMap.clear(); varCount = 0; maxVarCount = 0
    labelMap.clear(); labelCount = 1000
    ifCount = 0
    arrayVars.clear()  // Réinitialiser le suivi des tableaux

    val instrs = ListBuffer[T.Instruction]()

    // Assigner des IDs de label à toutes les fonctions et continuations
    for (defn <- p.defs) {
      defn match {
        case S.DefFun(fname, _, _) =>
          labelMap(fname) = labelCount
          labelCount += 1
        case S.DefCont(cname, _, _, _) =>
          labelMap(cname) = labelCount
          labelCount += 1
      }
    }

    // Créer la continuation de sortie avec un label connu
    val exitLabel = labelCount
    labelMap("__EXIT") = exitLabel
    labelCount += 1

    // Initialiser K = __EXIT (continuation de sortie)
    instrs += T.Push(exitLabel)
    instrs += T.IStore(0)  // v0 = K

    // Initialiser E = tableau vide
    instrs += T.Push(0)
    instrs += T.ANewarray
    instrs += T.AStore(1)  // v1 = E

    varCount = 2  // v0, v1 réservés ; commencer l'allocation à partir de v2

    // Compiler le main du programme
    instrs ++= compileTailExpr(p.main)
    
    // Suivre le varCount maximum depuis le main
    maxVarCount = math.max(maxVarCount, varCount)

    // ── Définitions de fonctions/continuations ─────────────────────────────────
    
    for (defn <- p.defs) {
      instrs ++= compileDef(defn)
    }

    // ── Continuation de sortie ─────────────────────────────────────────────────
    
    instrs += T.Labelize("__EXIT")
    instrs += T.Return

    // ── Table de dispatch ──────────────────────────────────────────────────────
    
    instrs ++= mkDispatch()

    // ── Calculer la taille de pile ────────────────────────────────────────────
    
    val stacksize = calculateMaxStack(instrs.result())
    val varsize = maxVarCount + 10  // Utiliser le varCount maximum observé dans toutes les portées
    T.Program(progname, (optiAnnulProg(instrs)).result(), varsize, stacksize)
  }

  // ── Compilations ─────────────────────────────────────────────

  def compileDef(d: S.Definition): List[T.Instruction] = d match {
    
    case S.DefFun(fname, args, expr) =>
      val instrs = ListBuffer[T.Instruction]()
      val savedVarMap = varMap.clone()
      val savedVarCount = varCount
      val savedArrayVars = arrayVars.clone()

      instrs += T.Labelize(fname)

      // Configurer la table des variables locales pour cette fonction
      varMap.clear()
      varMap("__K") = 0  // K dans v0
      varMap("__E") = 1  // E dans v1
      arrayVars.clear()
      arrayVars += "__E"  // E est toujours un tableau
      
      // Pré-analyse pour détecter les arguments de type tableau avant de créer les slots
      val tempVarMap = MMap[String, Int]()
      tempVarMap("__K") = 0
      tempVarMap("__E") = 1
      var tempCount = 2
      for (arg <- args) {
        tempVarMap(arg) = tempCount
        tempCount += 1
      }
      val oldVarMap = varMap.clone()
      varMap ++= tempVarMap
      detectArrayArgs(expr, args.toSet)
      varMap.clear()
      varMap ++= oldVarMap
      
      // Configuration des vrais slots
      varCount = 2
      for (arg <- args) {
        varMap(arg) = varCount
        varCount += 1
      }

      instrs ++= compileTailExpr(expr)

      maxVarCount = math.max(maxVarCount, varCount)

      // Restauration de l'état
      varMap.clear()
      varMap ++= savedVarMap
      varCount = savedVarCount
      arrayVars.clear()
      arrayVars ++= savedArrayVars

      instrs.result()

    case S.DefCont(cname, env, arg, expr) =>
      val instrs = ListBuffer[T.Instruction]()
      val savedVarMap = varMap.clone()
      val savedVarCount = varCount

      instrs += T.Labelize(cname)

      // Configuration de la table des variables locales 
      // K dans v0, E dans v1, résultat dans v2
      varMap.clear()
      varMap("__K") = 0
      varMap("__E") = 1
      varMap(arg) = 2  
      arrayVars.clear()
      arrayVars += "__E" 
      varCount = 3

      // Unbox l'env : E contient [ancien_K, ancien_E, var_sauv_0, var_sauv_1, ...]
      // v0 <- E[0]  (restaurer l'ancien K)
      instrs += T.ALoad(1)
      instrs += T.Push(0)
      instrs += T.AALoad
      instrs += T.Unbox
      instrs += T.IStore(0)

      // Allocation des emplacements pour les variables d'environnement sauvegardées avant de restaurer E
      for ((varname, idx) <- env.zipWithIndex) {
        varMap(varname) = varCount
        varCount += 1
      }

      // Extraction des variables sauvegardées de E[2], E[3], ...
      for ((varname, idx) <- env.zipWithIndex) {
        instrs += T.ALoad(1)
        instrs += T.Push(idx + 2)
        instrs += T.AALoad  // Récupère Object
        instrs += T.AStore(varMap(varname))  // Stocké comme Object
      }

      // v1 <- E[1]  (restaurer l'ancien E) — fait en dernier
      instrs += T.ALoad(1)
      instrs += T.Push(1)
      instrs += T.AALoad
      instrs += T.Checkarray
      instrs += T.AStore(1)

      instrs ++= compileTailExpr(expr)

      maxVarCount = math.max(maxVarCount, varCount)

      // Restauration de l'état
      varMap.clear()
      varMap ++= savedVarMap
      varCount = savedVarCount

      instrs.result()
  }

  def compileTailExpr(e: S.TailExpr): List[T.Instruction] = e match {

    case S.Let(id, e1, e2) =>
      val instrs = ListBuffer[T.Instruction]()
      instrs ++= compileBasicExpr(e1)  // Produit toujours un Object
      
      // Stocker seulement si ce n'est pas wildcard
      if (id != "_") {
        val slot = allocVar(id)
        instrs += T.AStore(slot)  // Tout est Object, toujours AStore
      } else {
        // Pour _, dépiler simplement la valeur s'il y en a une
      }
      
      instrs ++= compileTailExpr(e2)
      instrs.result()

    case S.If(cond, e1, e2) =>
      val instrs = ListBuffer[T.Instruction]()
      val elseLabel = s"if_else_$ifCount"
      ifCount += 1

      // Compilation de la condition 
      val (cmpOp, be1, be2) = cond
      instrs ++= compileBasicExpr(be1)
      instrs += T.Unbox
      instrs ++= compileBasicExpr(be2)
      instrs += T.Unbox
      // Saut vers else si la comparaison est False
      instrs += T.Ificmp(CompOp.neg(cmpOp), elseLabel)

      // Branche then
      instrs ++= compileTailExpr(e1)

      // Branche else
      instrs += T.Labelize(elseLabel)
      instrs ++= compileTailExpr(e2)

      instrs.result()

    case S.Call(f, args) =>
      val instrs = ListBuffer[T.Instruction]()

      f match {
        case S.Fun(fname) =>
          // Appel direct
          for (arg <- args) {
            instrs ++= compileBasicExpr(arg)
          }

          for (i <- args.indices.reverse) {
            instrs += T.AStore(i + 2)
          }
          instrs += T.Goto(fname)

        case _ =>
          // Appel indirect
          for (arg <- args) {
            instrs ++= compileBasicExpr(arg) 
          }

          for (i <- args.indices.reverse) {
            instrs += T.AStore(i + 2)
          }
          // Evaluation de f
          instrs ++= compileBasicExpr(f) 
          instrs += T.Unbox            // Convertir en int pour tableswitch
          instrs += T.Goto("dispatch")
      }

      instrs.result()

    case S.Ret(e) =>
      val instrs = ListBuffer[T.Instruction]()
      
      // Load K 
      instrs += T.ILoad(0)
      
      // Évaluation du résultat
      instrs ++= compileBasicExpr(e)
      
      // Stocker le résultat 
      instrs += T.AStore(2)
      
      // Dispatch vers la continuation
      instrs += T.Goto("dispatch")
      
      instrs.result()

    case S.PushCont(cname, saves, e) =>
      val instrs = ListBuffer[T.Instruction]()

      // Création d'un nouveau tableau d'environnement 
      val envSize = 2 + saves.length
      instrs += T.Push(envSize)
      instrs += T.ANewarray

      // Stockage de l'ancien K à E[0] (boxé)
      instrs += T.Dup
      instrs += T.Push(0)
      instrs += T.ILoad(0)  // charger K
      instrs += T.Box
      instrs += T.AAStore

      // Stockage de l'ancien E à E[1]
      instrs += T.Dup
      instrs += T.Push(1)
      instrs += T.ALoad(1)  // charger E
      instrs += T.AAStore

      // Stockage des variables sauvegardées à E[2], E[3] etc
      for ((varname, idx) <- saves.zipWithIndex) {
        if (varMap.contains(varname)) {
          instrs += T.Dup
          instrs += T.Push(idx + 2)
          instrs += T.ALoad(varMap(varname))  // Déjà Object, pas besoin de Box
          instrs += T.AAStore
        }
      }

      instrs += T.AStore(1)

      // Définir K = ID
      if (labelMap.contains(cname)) {
        instrs += T.Push(labelMap(cname))
        instrs += T.IStore(0)
      }

      instrs ++= compileTailExpr(e)

      instrs.result()
  }

  def compileBasicExpr(e: S.BasicExpr): List[T.Instruction] = e match {

    case S.Num(n) =>
      List(T.Push(n), T.Box) 

    case S.Str(s) =>
      List(T.Ldc(s))

    case S.Fun(fname) =>
      // Retourner l'ID d'étiquette pour cette fonction, boxé
      if (labelMap.contains(fname)) {
        List(T.Push(labelMap(fname)), T.Box)
      } else {
        List(T.Push(0), T.Box) 
      }

    case S.Var(id) =>
      if (varMap.contains(id)) {
        List(T.ALoad(varMap(id)))
      } else {
        throw new Invalid(s"Variable inconnue : $id")
      }

    case S.BLet(id, e1, e2) =>
      val instrs = ListBuffer[T.Instruction]()
      instrs ++= compileBasicExpr(e1)
      
      if (id != "_") {
        val slot = allocVar(id)
        instrs += T.AStore(slot) 
      }
      
      instrs ++= compileBasicExpr(e2)
      instrs.result()

    case S.BIf(cond, e1, e2) =>
      val instrs = ListBuffer[T.Instruction]()
      val elseLabel = s"bif_else_$ifCount"
      val endLabel = s"bif_end_$ifCount"
      ifCount += 1

      val (cmpOp, be1, be2) = cond
      instrs ++= compileBasicExpr(be1)
      instrs += T.Unbox  
      instrs ++= compileBasicExpr(be2)
      instrs += T.Unbox
      instrs += T.Ificmp(CompOp.neg(cmpOp), elseLabel)

      instrs ++= compileBasicExpr(e1)
      instrs += T.Goto(endLabel)

      instrs += T.Labelize(elseLabel)
      instrs ++= compileBasicExpr(e2)

      instrs += T.Labelize(endLabel)
      instrs.result()

    case S.Op(op, e1, e2) =>
      val instrs = ListBuffer[T.Instruction]()
      instrs ++= compileBasicExpr(e1)
      instrs += T.Unbox
      instrs ++= compileBasicExpr(e2)
      instrs += T.Unbox 
      instrs += T.IOp(op)  // Produit un int
      instrs += T.Box
      instrs.result()

    case S.Prim(prim, args) =>
      val instrs = ListBuffer[T.Instruction]()

      prim match {
        case Printint => 
          for (arg <- args) {
            instrs ++= compileBasicExpr(arg) 
            instrs += T.Unbox 
          }
          instrs += T.IPrint
          
        case Printstr => 
          for (arg <- args) {
            instrs ++= compileBasicExpr(arg) 
            instrs += T.Checkstring
          }
          instrs += T.SPrint
          
        case Cat => 
          for (arg <- args) {
            instrs ++= compileBasicExpr(arg)
            instrs += T.Checkstring  
          }
          instrs += T.SCat
          
        case Tuple =>
          // Créer un tableau et le remplir avec les arguments 
          val n = args.length
          instrs += T.Push(n)
          instrs += T.ANewarray
          
          for ((arg, idx) <- args.zipWithIndex) {
            instrs += T.Dup
            instrs += T.Push(idx)
            instrs ++= compileBasicExpr(arg) 
            instrs += T.AAStore
          }
          
        case New =>
          for (arg <- args) {
            instrs ++= compileBasicExpr(arg)  
            instrs += T.Unbox 
          }
          instrs += T.ANewarray
          
        case Get =>
          // args = [tableau, index]
          instrs ++= compileBasicExpr(args(0))  
          instrs += T.Checkarray  
          instrs ++= compileBasicExpr(args(1))  
          instrs += T.Unbox  
          instrs += T.AALoad
          
        case Set =>
          // args = [tableau, index, valeur]
          instrs ++= compileBasicExpr(args(0))  
          instrs += T.Checkarray  
          instrs ++= compileBasicExpr(args(1))  
          instrs += T.Unbox  
          instrs ++= compileBasicExpr(args(2))  
          instrs += T.AAStore
          
        case _ =>
          for (arg <- args) {
            instrs ++= compileBasicExpr(arg)
          }
          instrs += T.Comment(s"Primitive non gérée : $prim")
      }

      instrs.result()
  }

  // ── Table de dispatch ────────────────────────────────────────────────────────

  def mkDispatch(): List[T.Instruction] = {
    val instrs = ListBuffer[T.Instruction]()
    
    instrs += T.Labelize("dispatch")
    
    // La pile a l'ID d'étiquette au sommet (de ILoad(0) dans Ret ou d'un Call indirect)
    // Tableswitch le dépile et saute vers l'étiquette correspondante
    
    val labelList = labelMap.toList.sortBy(_._2).map(_._1)
    val minLabel = if (labelMap.nonEmpty) labelMap.values.min else 1000
    
    instrs += T.Tableswitch(minLabel, labelList, "__EXIT")
    
    instrs.result()
  }

  // == Fonctions auxiliaires =====================================================

  // Parcourt une TailExpr pour détecter quels arguments sont utilisés comme tableaux
  def detectArrayArgs(e: S.TailExpr, argNames: Set[String]): Unit = e match {
    case S.Let(_, e1, e2) =>
      detectArrayArgsBasic(e1, argNames)
      detectArrayArgs(e2, argNames)
    case S.If(_, e1, e2) =>
      detectArrayArgs(e1, argNames)
      detectArrayArgs(e2, argNames)
    case S.Call(_, args) =>
      args.foreach(detectArrayArgsBasic(_, argNames))
    case S.Ret(e1) =>
      detectArrayArgsBasic(e1, argNames)
    case S.PushCont(_, _, e1) =>
      detectArrayArgs(e1, argNames)
  }

  def detectArrayArgsBasic(e: S.BasicExpr, argNames: Set[String]): Unit = e match {
    case S.Prim(Get | Set, args) =>
      // Si le premier argument est une variable argument, c'est un tableau
      args.headOption match {
        case Some(S.Var(id)) if argNames.contains(id) =>
          arrayVars += id
        case _ =>
      }
      args.foreach(detectArrayArgsBasic(_, argNames))
    case S.BLet(_, e1, e2) =>
      detectArrayArgsBasic(e1, argNames)
      detectArrayArgsBasic(e2, argNames)
    case S.BIf(_, e1, e2) =>
      detectArrayArgsBasic(e1, argNames)
      detectArrayArgsBasic(e2, argNames)
    case S.Op(_, e1, e2) =>
      detectArrayArgsBasic(e1, argNames)
      detectArrayArgsBasic(e2, argNames)
    case S.Prim(_, args) =>
      args.foreach(detectArrayArgsBasic(_, argNames))
    case _ =>
  }

  def isArrayExpr(e: S.BasicExpr): Boolean = e match {
    case S.Prim(Tuple, _) => true
    case S.Prim(New, _) => true
    case S.Var("__E") => true 
    case S.Var(id) => arrayVars.contains(id)
    case S.BLet(_, e1, e2) => isArrayExpr(e2)  // Le résultat est celui de e2
    case S.BIf(_, e1, e2) => isArrayExpr(e1) || isArrayExpr(e2)  // Si l'un est tableau, on suppose tableau
    case _ => false 
  }

  def allocVar(id: String): Int = {
    if (varMap.contains(id)) {
      varMap(id)
    } else {
      val slot = varCount
      varMap(id) = slot
      varCount += 1
      slot
    }
  }

  def calculateMaxStack(instrs: List[T.Instruction]): Int = {
    var currentHeight = 0
    var maxHeight = 0
    var prevInstr: Option[T.Instruction] = None

    for (instr <- instrs) {
      instr match {
        // Étiquettes de fonction/continuation → hauteur = 0
        case T.Labelize(label) if !label.startsWith("if_") && 
                                  !label.startsWith("bif_") &&
                                  !label.contains("_else_") &&
                                  !label.contains("_end_") =>
          currentHeight = 0
        
        case _ =>
      }
      
      // Après Goto dispatch → hauteur = 0 (l'instruction suivante démarre de zéro)
      if (prevInstr == Some(T.Goto("dispatch"))) {
        currentHeight = 0
      }
      
      // Après Goto bif_end_* → hauteur -= 1 (pour la branche else qui a poussé le résultat)
      prevInstr match {
        case Some(T.Goto(label)) if label.startsWith("bif_end_") =>
          currentHeight = math.max(0, currentHeight - 1)
        case _ =>
      }

      val use = T.stackUse(instr)
      
      maxHeight = math.max(maxHeight, currentHeight + use.needed + use.max)
      
      currentHeight = math.max(0, currentHeight + use.delta)
      
      prevInstr = Some(instr)
    }

    math.max(maxHeight, 10)
  }

  // ── Optimisations ──────────────────────────────────────────────────────────────────

  def optiAnnulProg(instrs: ListBuffer[T.Instruction]): ListBuffer[T.Instruction] = {
    var lastInstr = instrs.head // Initialiser avec la première instruction
    var newInstrs = ListBuffer[T.Instruction]()
    for (instr <- instrs.tail) {
      instr match {
        case T.Box if lastInstr == T.Unbox =>
          // Unbox suivi de Box
          lastInstr = T.Comment("Unbox/Box annulés")

        case T.Unbox if lastInstr == T.Box =>
          // Box suivi de Unbox
          lastInstr = T.Comment("Box/Unbox annulés")

        case T.ALoad(slot) if lastInstr == T.AStore(slot) =>
          // AStore suivi de ALoad sur le même slot
          lastInstr = T.Comment(s"ALoad/AStore annulés pour slot $slot")

        case T.ILoad(slot) if lastInstr == T.IStore(slot) =>
          // IStore suivi de ILoad sur le même slot
          lastInstr = T.Comment(s"ILoad/IStore annulés pour slot $slot")

        case _ =>
          newInstrs += lastInstr
          lastInstr = instr
      }
    }
    newInstrs += lastInstr
    if (instrs.sameElements(newInstrs)) {
      instrs // Pas de changement
    } else {
      optiAnnulProg(newInstrs) // Répéter jusqu'à stabilisation
    }
  }
}