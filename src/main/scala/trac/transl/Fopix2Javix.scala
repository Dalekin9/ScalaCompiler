/* This module implements a compiler from Fopix to Javix. */

package trac.transl

object Fopix2Javix {

  import trac._
  import trac.PrimOp._
  import trac.BinOp._
  import trac.fopix.{AST=>S}
  import trac.javix.{AST=>T}
  import scala.collection.mutable.ListBuffer

  var vars = Map[String, Int]()
  var labels = Map[String, Int]()
  var acc = 0
  var ifelseacc = 0
  var labelsacc = 1001
  var callacc = 0

  def compile (progname:String,p:S.Program) : T.Program = {
    val varsize = 100
    val stacksize = 1000
    val instrs = progCompile(p, ListBuffer(), ListBuffer())
    T.Program(progname,instrs.result(),varsize,stacksize)
  }

  def progCompile (p:S.Program, vlist:ListBuffer[T.Instruction], dlist:ListBuffer[T.Instruction]) : ListBuffer[T.Instruction] = {
    p match {
      case List()  => { val instrs = ListBuffer[T.Instruction](); instrs ++= vlist; instrs += T.Return; instrs ++= dlist; instrs ++= mkDispatch() }
      case (x @ S.Val(_,_)) :: xs => { progCompile(xs, vlist ++= compileDefinition(x), dlist) }
      case (x @ S.Def(_,_,_)) :: xs => { progCompile(xs, vlist, dlist ++= compileDefinition(x)) }
    }
  }

  def compileDefinition (defin:S.Definition) : List[T.Instruction]= {
    defin match {
      case S.Val(id, e) =>
        val slot = acc; acc += 1; vars += (id -> slot)
        val instrs = compileExpr(e)
        if (id == "_") instrs else instrs :+ T.IStore(slot)
        
      case S.Def(fid, args, e) => { 
        val tmp = labels.get(fid);
        tmp match {
          case None => labels += (fid -> labelsacc);labelsacc += 1;
          case Some(x) => Unit;
        }
        
        val tmpList = ListBuffer[T.Instruction]();
        tmpList += T.Labelize(s"$fid"+"_body");
        var funMap = Map[String,Int]()
        for(i <- 0 until args.size){
          funMap += (args(i) -> i)
        }
        if (args.size > acc) acc = args.size
        tmpList ++= compileExprFun(e, funMap);

        tmpList += T.Swap;
        tmpList += T.Goto("dispatch");
        tmpList.result()
      }
    }
  }

  def mkDispatch() : List[T.Instruction] = {
    if (callacc == 0) {
      List()
    } else {
      val tmpList = ListBuffer[T.Instruction]();
      tmpList += T.Labelize("dispatch");
      
      val contLabels = (1000 until (1000 + callacc)).map("call_cont_" + _).toList
      tmpList += T.Tableswitch(1000, contLabels, "exit")
      tmpList += T.Labelize("exit")
      tmpList.result()
    }
  }
  
  def compileExprFun(expr:S.Expr, funvars:Map[String,Int]) : List[T.Instruction] = {
    var funvarss = funvars;
    var funacc = funvarss.size;
    expr match {
      case S.Num(n) => List(T.Push(n))

      case S.Str(s) => List(T.Ldc(s))

      case S.Fun(fid) => {
        checkID(labels,fid,1)
      }

      case S.Var(id) => {
        checkID(funvarss,id,0);
      }

      case S.Let(id, e1, e2) => {
        val tmpList = ListBuffer[T.Instruction]();
        funvarss += (id -> acc);  
        funacc += 1;
        val resTmp = compileExprFun(e1,funvarss);
        
        tmpList ++= resTmp;
        tmpList += T.IStore(acc);
        val newAcc = accCount(resTmp,0);
        funvarss += (id -> funacc); 
        funacc = funacc + newAcc + 1;
        tmpList ++= compileExprFun(e2,funvarss);

        tmpList.result()
      }

      case S.If(exprCond, exprThen, exprElse) => {
        val tmpList = ListBuffer[T.Instruction]();
        tmpList ++= compileExprFun(exprCond, funvarss);
        tmpList ++= List(T.If(CompOp.Eq, "ifelse_" + ifelseacc)); 
        
        // Then 
        tmpList ++= compileExprFun(exprThen, funvarss);
        tmpList ++= List(T.Goto("ifexit_" + ifelseacc));

        // Else 
        tmpList ++= List(T.Labelize("ifelse_" + ifelseacc));
        val exitLabel = ifelseacc;
        ifelseacc += 1;
        tmpList ++= compileExprFun(exprElse, funvarss);
        tmpList ++= List(T.Labelize("ifexit_" + exitLabel));
        tmpList.result
      }

      case S.Op(op, e1, e2) => {
        val tmpList = ListBuffer[T.Instruction]();
        tmpList ++= compileExprFun(e1, funvarss);
        tmpList ++= compileExprFun(e2, funvarss);
        if(BinOp.isArith(op))
          tmpList ++= List(T.IOp(BinOp.toArith(op))) 
        else {
          tmpList ++= List(T.Ificmp(BinOp.toCmp(op),"skip_comp_" + ifelseacc));
          tmpList ++= List(T.Push(0));
          tmpList ++= List(T.Goto("end_comp_" + ifelseacc));
          tmpList ++= List(T.Labelize("skip_comp_" + ifelseacc));
          tmpList ++= List(T.Push(1));
          tmpList ++= List(T.Labelize("end_comp_" + ifelseacc));
          ifelseacc += 1;
        }
        tmpList.result
      }

      case S.Prim(primop, args) => matchPrim(primop,args,funvarss)

      case S.Call(exprFun, args) => {
        val tmpList = ListBuffer[T.Instruction]();
        val contId = 1000 + callacc

        val slotsToSave = (0 until args.size).flatMap(i =>
          funvarss.find(_._2 == i).map(kv => (kv._1, i))
        ).toList
        for ((_, slot) <- slotsToSave) tmpList += T.ILoad(slot)

        // return adress
        tmpList += T.Push(contId)

        for (i <- 0 until args.size) tmpList ++= compileExprFun(args(i), funvarss)
        for (i <- (0 until args.size).reverse) tmpList += T.IStore(i)

        tmpList ++= List(T.Goto(getLabelFormInstr(exprFun)))
        tmpList += T.Labelize("call_cont_" + contId)
        callacc += 1

        // Restore variables
        for ((name, slot) <- slotsToSave.reverse) {
          tmpList += T.Swap
          tmpList += T.IStore(slot)
          funvarss = funvarss + (name -> slot)
        }

        tmpList.result
      } 
    }
  }

  def compileExpr (expr:S.Expr) : List[T.Instruction] = {
    expr match {
      case S.Num(n) => List(T.Push(n))

      case S.Str(s) => List(T.Ldc(s))

      case S.Fun(fid) => {
        checkID(labels,fid,1)
      }

      case S.Var(id) => {
        checkID(vars,id,0)
      }
      case S.Let(id, e1, e2) => {
        val tmpList = ListBuffer[T.Instruction]();
        vars += (id -> acc);  
        acc += 1;
        val resTmp = compileExpr(e1);
        
        tmpList ++= resTmp;
        tmpList += T.IStore(acc);
        val newAcc = accCount(resTmp,0);
        vars += (id -> acc); 
        acc = acc + newAcc + 1;
        tmpList ++= compileExpr(e2);

        tmpList.result()
      }

      case S.If(exprCond, exprThen, exprElse) => {
        val tmpList = ListBuffer[T.Instruction]();
        tmpList ++= compileExpr(exprCond);
        tmpList ++= List(T.If(CompOp.Eq, "ifelse_" + ifelseacc)); 
        tmpList ++= compileExpr(exprThen);
        tmpList ++= List(T.Goto("ifexit_" + ifelseacc));

        tmpList ++= List(T.Labelize("ifelse_" + ifelseacc));
        val exitLabel = ifelseacc;
        ifelseacc += 1;
        tmpList ++= compileExpr(exprElse);
        tmpList ++= List(T.Labelize("ifexit_" + exitLabel));
        tmpList.result
      }

      case S.Op(op, e1, e2) => {
        val tmpList = ListBuffer[T.Instruction]();
        tmpList ++= compileExpr(e1);
        tmpList ++= compileExpr(e2);
        if(BinOp.isArith(op))
          tmpList ++= List(T.IOp(BinOp.toArith(op))) 
        else {
          tmpList ++= List(T.Ificmp(BinOp.toCmp(op),"skip_comp_" + ifelseacc));
          tmpList ++= List(T.Push(0));
          tmpList ++= List(T.Goto("end_comp_" + ifelseacc));
          tmpList ++= List(T.Labelize("skip_comp_" + ifelseacc));
          tmpList ++= List(T.Push(1));
          tmpList ++= List(T.Labelize("end_comp_" + ifelseacc));
          ifelseacc += 1;
        }
        tmpList.result
      }


      case S.Prim(primop, args) => matchPrim(primop,args, Map[String,Int]())

      case S.Call(exprFun, args) => {
        val tmpList = ListBuffer[T.Instruction]();
        val contId = 1000 + callacc

        tmpList += T.Push(contId)
        for (i <- 0 until args.size) tmpList ++= compileExpr(args(i))
        for (i <- (0 until args.size).reverse) tmpList += T.IStore(i)

        tmpList ++= List(T.Goto(getLabelFormInstr(exprFun)))
        tmpList += T.Labelize("call_cont_" + contId)
        callacc += 1

        tmpList.result
      } 
    }
  }

  def mkPrimJavix(args:List[S.Expr],p:List[T.Instruction], optMap : Map[String,Int]) : List[T.Instruction] = {
    val tmpList = ListBuffer[T.Instruction]();
    tmpList ++= matchListExpr(args, ListBuffer( ), optMap).result();
    tmpList ++= p;
    tmpList.result
  }

  def matchListExpr (args:List[S.Expr], instrs : ListBuffer[T.Instruction], optMap : Map[String,Int]) : ListBuffer[T.Instruction] = {
    args match {
      case List()  => { instrs }
      case x :: xs => { 
        optMap.size match{
          case 0 => matchListExpr(xs, instrs ++= compileExpr(x), optMap)
          case _ => matchListExpr(xs, instrs ++= compileExprFun(x,optMap), optMap)
        }
      }
    }
  }

  def accCount(instrs:List[T.Instruction], newAcc:Int) : Int = {
    instrs match {
      case List() => newAcc
      case T.IStore(x) :: xs => accCount(xs, newAcc+1)
      case _ :: xs => accCount(xs, newAcc)
    }
  }

  def matchPrim(p:PrimOp.T, args:List[S.Expr], optMap: Map[String, Int]) : List[T.Instruction] = {
    p match {
      case Printint => mkPrimJavix(args,List(T.IPrint), optMap)
      case Printstr => mkPrimJavix(args,List(T.SPrint), optMap)
      case Cat => mkPrimJavix(args,List(T.SCat), optMap)
      case Tuple => mkPrimJavix(args,List(T.ANewarray), optMap)
      case New => mkPrimJavix(args,List(T.ANewarray), optMap)
      case Get => mkPrimJavix(args,List(T.AALoad), optMap)
      case Set => mkPrimJavix(args,List(T.AAStore), optMap)
      case _ => mkPrimJavix(args,List(T.Comment("Not a Prim Case")), optMap)
    }
 }

 def checkID(m:Map[String,Int],id:String,inst:Int) : List[T.Instruction] = {
    val tmp = m.get(id);
    tmp match {
      case None => throw new Invalid("Label is not found")
      case Some(x) => {if (inst == 0) List(T.ILoad(x)) 
                      else List(T.Push(x))}
    }
  }    

  def getValueFromInstr(instr:S.Expr) : Int =
    instr match{
      case S.Num(n) => n
      case _ => -1000
    }

  def getLabelFormInstr(instr:S.Expr) : String = 
    instr match {
      case S.Var(id) => id
      case S.Fun(fid) => s"$fid" +"_body"
      case _ => "not found"
    }
 
}