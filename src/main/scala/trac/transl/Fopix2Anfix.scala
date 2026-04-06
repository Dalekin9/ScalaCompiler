/* This module implements a translation from Fopix to Anfix */

// TODO : To finish !!

package trac.transl

object Fopix2Anfix {

import trac._
import trac.fopix.{AST=>S}
import trac.anfix.{AST=>T}

//Générateur de variables nommée "_anfXXX"
var cpt = 0
def fresh () : String = {
  cpt += 1
  "_anf" + cpt
}

def trans(p:S.Program) : T.Program = {
  cpt = 0
  p.map(trans).map(optimizeDef)
}

def trans(d:S.Definition) : T.Definition = 
  d match {
    case S.Val(id,e) => T.Val(id,trans(e))
    case S.Def(fid,args,e) => T.Def(fid,args,trans(e))
  }

def trans(e:S.Expr) : T.Expr = 
  e match {
    case S.Num(n) => T.Simple(T.Num(n))
    case S.Str(s) => T.Simple(T.Str(s))
    case S.Var(id) => T.Simple(T.Var(id))
    case S.Fun(fid) => T.Simple(T.Fun(fid))
    case S.Let(id,e1,e2) => T.Let(id,trans(e1),trans(e2))

    case S.If(e1,e2,e3) =>
      // Si e1 n'est pas une Op, on appelle transSimple sur e1 (exemple callif)
      e1 match {
        case S.Op(o,a,b) if BinOp.isCmp(o) =>
          val (b1,s1) = transSimple(a)
          val (b2,s2) = transSimple(b)
          val cond = (BinOp.toCmp(o), s1, s2)
          mkLets(b1 ++ b2, T.If(cond, trans(e2), trans(e3)))

        case _ =>
          val (b,s) = transSimple(e1)
          val cond = (CompOp.Eq, s, T.Num(1))
          mkLets(b,T.If(cond, trans(e2), trans(e3)))
      }

    case S.Op(o,e1,e2) =>
      // Vu qu'il n'existe pas de comparaison en dehors d'un if
      // On la transforme en if qui produit 1 ou 0
      if (BinOp.isArith(o)) {
        val (b1,s1) = transSimple(e1)
        val (b2,s2) = transSimple(e2)
        mkLets(b1 ++ b2,T.Op(BinOp.toArith(o), s1, s2))
      } else {
        val (b1,s1) = transSimple(e1)
        val (b2,s2) = transSimple(e2)
        val cond = (BinOp.toCmp(o), s1, s2)
        mkLets(b1 ++ b2, T.If(cond,T.Simple(T.Num(1)),T.Simple(T.Num(0))))
      }
      
    // Pour prim et call, on applique transSimple sur la liste d'args
    case S.Prim(p,args) => {
      val argsTrans = args.map(transSimple)
      val lets = argsTrans.flatMap(_._1)
      val simples = argsTrans.map(_._2)

      mkLets(lets, T.Prim(p,simples))
    }

    case S.Call(f,args) =>{
      val (bf,sf) = transSimple(f)

      val argsTrans = args.map(transSimple)
      val lets = bf ++ argsTrans.flatMap(_._1)
      val simples = argsTrans.map(_._2)
      mkLets(lets, T.Call(sf,simples))
    }

    case _ => throw new Exception("Not an expr")
  }

// Si c'est une SimplExpr, retourne juste l'expr
// Sinon, l'englobe dans une variable fraiche
def transSimple(e: S.Expr): (List[(T.Ident, T.Expr)], T.SimplExpr) =
  e match {
    // Cas de base : déjà simple
    case S.Num(n)  => (Nil, T.Num(n))
    case S.Str(s)  => (Nil, T.Str(s))
    case S.Var(id) => (Nil, T.Var(id))
    case S.Fun(f)  => (Nil, T.Fun(f))

    // Cas complexe : on décompose, on crée une variable pour le résultat
    case _ =>
      val x = fresh()
      // On utilise une version de trans qui garantit que le résultat 
      // est une expression Anfix "plate" (Op, Prim, Call ou Simple)
      val t = transToFlat(e) 
      (List((x, t)), T.Var(x))
  }

def transToFlat(e: S.Expr): T.Expr = e match {
  case S.Op(o, e1, e2) if BinOp.isArith(o) =>
    val (b1, s1) = transSimple(e1)
    val (b2, s2) = transSimple(e2)
    mkLets(b1 ++ b2, T.Op(BinOp.toArith(o), s1, s2))

  case S.Call(f, args) =>
    val (bf, sf) = transSimple(f)
    val argsTrans = args.map(transSimple)
    val lets = bf ++ argsTrans.flatMap(_._1)
    mkLets(lets, T.Call(sf, argsTrans.map(_._2)))

  case S.Prim(p, args) =>
    val argsTrans = args.map(transSimple)
    mkLets(argsTrans.flatMap(_._1), T.Prim(p, argsTrans.map(_._2)))

  // Si c'est un If ou un Let, on est obligé de garder la structure, 
  // mais trans(e) s'occupera d'aplatir l'intérieur.
  case _ => trans(e)
}

def mkLets(lets: List[(T.Ident,T.Expr)], body: T.Expr) : T.Expr =
  lets match {
    case Nil => body
    case (id,e)::rest =>
      T.Let(id,e,mkLets(rest,body))
  }

// ─── Optimisation : réduction des variables intermédiaires ───────────────────

// Compte les occurrences de id dans une SimplExpr
def countOccSimpl(id: T.Ident, e: T.SimplExpr): Int = e match {
  case T.Var(x) => if (x == id) 1 else 0
  case _ => 0
}

// Compte les occurrences de id dans une Expr
def countOcc(id: T.Ident, e: T.Expr): Int = e match {
  case T.Simple(s) => countOccSimpl(id, s)
  case T.Let(x, e1, e2) => countOcc(id, e1) + (if (x == id) 0 else countOcc(id, e2))
  case T.If((_, s1, s2), e2, e3) => countOccSimpl(id, s1) + countOccSimpl(id, s2) + countOcc(id, e2) + countOcc(id, e3)
  case T.Op(_, s1, s2) => countOccSimpl(id, s1) + countOccSimpl(id, s2)
  case T.Prim(_, args) => args.map(countOccSimpl(id, _)).sum
  case T.Call(f, args) => countOccSimpl(id, f) + args.map(countOccSimpl(id, _)).sum
}

// Vérifie si une expression est pure (sans effets de bord impératifs)
def isPure(e: T.Expr): Boolean = e match {
  case T.Simple(_) => true
  case T.Op(_, _, _) => true
  case T.Let(_, e1, e2) => isPure(e1) && isPure(e2)
  case T.If(_, e1, e2) => isPure(e1) && isPure(e2)
  case T.Call(_, _) => false  // appel de fonction : effets possibles
  case T.Prim(p, _) => p match {
    case PrimOp.Get => true   // lecture seule
    case _ => false  // New, Set, Printint, Printstr, Cat, Tuple : effets
  }
}

// Substitue toutes les occurrences de id par s dans une SimplExpr
def substSimp(id: T.Ident, s: T.SimplExpr, e: T.SimplExpr): T.SimplExpr = e match {
  case T.Var(x) => if (x == id) s else e
  case _ => e
}

// Substitue toutes les occurrences de id par s dans une Expr
// Utilisé pour les variables simples (SimplExpr au RHS)
def subst(id: T.Ident, s: T.SimplExpr, e: T.Expr): T.Expr = e match {
  case T.Simple(se) => T.Simple(substSimp(id, s, se))
  case T.Let(x, e1, e2) => {
    val e1s = subst(id, s, e1)
    val e2s = if (x == id) e2 else subst(id, s, e2)  // ne pas substituer sous la liaison
    T.Let(x, e1s, e2s)
  }
  case T.If((op, s1, s2), e2, e3) =>
    T.If((op, substSimp(id, s, s1), substSimp(id, s, s2)), subst(id, s, e2), subst(id, s, e3))
  case T.Op(o, s1, s2) => T.Op(o, substSimp(id, s, s1), substSimp(id, s, s2))
  case T.Prim(p, args) => T.Prim(p, args.map(substSimp(id, s, _)))
  case T.Call(f, args) => T.Call(substSimp(id, s, f), args.map(substSimp(id, s, _)))
}

// Substitue exactement une occurrence de id par e1 dans e2 (pour les linéaires)
// Retourne (expr_résultante, substitution_effectuée)
def substOnce(id: T.Ident, e1: T.Expr, e2: T.Expr): (T.Expr, Boolean) = e2 match {
  case T.Simple(T.Var(x)) if x == id => (e1, true)
  case T.Simple(_) => (e2, false)
  case T.Let(x, rhs, body) =>
    // On cherche d'abord dans rhs
    val (rhs2, done) = substOnce(id, e1, rhs)
    if (done) (T.Let(x, rhs2, body), true)
    else if (x == id) (T.Let(x, rhs2, body), false)  // id masqué par cette liaison
    else {
      val (body2, done2) = substOnce(id, e1, body)
      (T.Let(x, rhs2, body2), done2)
    }

  case T.If((op, s1, s2), et, ef) =>
    // Les SimplExpr dans la condition ne peuvent pas accueillir e1 (qui est une Expr)
    // donc on cherche seulement dans les branches
    val (et2, done) = substOnce(id, e1, et)
    if (done) (T.If((op, s1, s2), et2, ef), true)
    else {
      val (ef2, done2) = substOnce(id, e1, ef)
      (T.If((op, s1, s2), et2, ef2), done2)
    }

  case _ => (e2, false)  // Op, Prim, Call : id ne peut apparaître que comme SimplExpr
}

// Passe principale d'optimisation sur une Expr
def optimize(e: T.Expr): T.Expr = e match {
  case T.Let(id, e1, e2) =>
    val e1o = optimize(e1)
    val e2o = optimize(e2)
    val uses = countOcc(id, e2o)

    // Cas 1 : variable morte et définition pure → on supprime
    if (uses == 0 && isPure(e1o)) e2o

    // Cas 2 : RHS est une SimplExpr → on inline partout (même si plusieurs uses)
    else e1o match {
      case T.Simple(s) => subst(id, s, e2o)
      case _ =>
        // Cas 3 : variable linéaire et définition pure → on inline la seule occurrence
        // mais seulement si substOnce a réussi (l'occurrence était dans une position
        // qui peut accueillir une Expr, pas dans un argument de Call/Prim)
        if (uses == 1 && isPure(e1o)) {
          val (e2inlined, done) = substOnce(id, e1o, e2o)
          if (done) e2inlined else T.Let(id, e1o, e2o)
        } else
          T.Let(id, e1o, e2o)
    }

  case T.If(c, e1, e2)  => T.If(c, optimize(e1), optimize(e2))
  case other => other
}

def optimizeDef(d: T.Definition): T.Definition = d match {
  case T.Val(id, e) => T.Val(id, optimize(e))
  case T.Def(fid, args, e) => T.Def(fid, args, optimize(e))
}

}