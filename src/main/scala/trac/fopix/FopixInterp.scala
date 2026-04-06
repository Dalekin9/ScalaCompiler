
// Interpretation of Fopix programs

package trac.fopix

object Interp {

import scala.annotation.tailrec
import scala.collection.mutable.{Map => MutableMap}
import trac._
import trac.fopix.AST._
import trac.PrimOp._

type Address = Int

type Block = Array[Result]
type Memory = MutableMap[Address,Block]

type Env = Map[Ident,Result]  // immutable map of variables

sealed abstract class Result {
  // Customized pretty-print of interpretation results
  override def toString : String =
    this match {
      case RUnit => "()"
      case RInt(n) => n.toString
      case RStr(s) => "\""+s+"\""
      case RBool(b) => b.toString
      case RBlk(a) => "@" + a.toString
      case RFun(f,args) => f + args.mkString("(", ",", ")")
    }
}

case object RUnit                                extends Result
case class RInt (n:Int)                          extends Result
case class RStr (s:String)                       extends Result
case class RBool (b:Boolean)                     extends Result
case class RBlk (a:Address)                      extends Result
case class RFun (f:FunIdent, args:List[Result])  extends Result

def getInt (r:Result,msg:String) : Int =
 r match {
   case RInt(n) => n
   case _ => throw new Invalid(msg + " is not an integer")
 }

// NB: in RFun, args is empty unless you try to accept partial application
// and over-applications

// Global mutable elements for interpretation : 

var allPrints : List[String] = List()
var memsize = 0
val mem : Memory = MutableMap.empty

// Map des définitions de variables
val fundefs : MutableMap[FunIdent, (List[Ident], Expr)] = MutableMap()

def reset () : Unit = {
  allPrints = List()
  memsize = 0
  mem.clear()
}

def eval (p:Program) : String = {
  reset()
  val initEnv : Env = Map.empty
  eval(initEnv,p)
  StringContext.processEscapes(allPrints.reverse.mkString)
}

def eval (env:Env,p:Program) : Env =
  p match {
    case Nil => env
    case Val(x,e) :: p => eval(env + (x -> eval(env,e)), p)
    case Def(f,args,e) :: p => {
      //Stockage des définitions dans la map avant d'eval
      fundefs += (f -> (args,e))
      eval(env,p)
    }
  }

def eval(env:Env,e:Expr) : Result =
  e match {
    case Num(n) => RInt(n)
    case Str(s) => RStr(s)
    case Var(v) => env(v)
    case Fun(f) => RFun(f,List())
    case Op(o,e1,e2) => binop(o,eval(env,e1),eval(env,e2))    
    case If(e1,e2,e3) => {
      // Evaluation de la condition.
      // Accepte RBool(true)/RBool(false), mais aussi RInt où 0 = false et 0 =! true
      eval(env,e1) match {
        case RBool(true) => eval(env,e2)
        case RBool(false) => eval(env,e3)
        case RInt(0) => eval(env,e3)   // 0 is false
        case RInt(_) => eval(env,e2)   // non-zero is true
        case _ => throw new Invalid("If condition is not a boolean or integer")
      }
    }
    case Let(x,e1,e2) => { 
      val envtmp = env + (x -> eval(env,e1)); 
      eval(envtmp,e2)
    }
    case Prim(p,l) => prim(p,l.map(eval(env,_)))
    case Call(e,l) =>  eval(env,e) match {
      //Si l'expression est une fonction...
      case RFun(f,_) =>
        //On la cherche dans la map
        val (params, body) = fundefs.getOrElse(f,throw new Invalid("Unknown function: " + f))
        //Puis on vérifie que la liste des arguments fait la bonne taille
        val args = l.map(eval(env,_))
        if (args.length != params.length)
          throw new Invalid("Wrong arity in call to " + f)
        //Avant de tout mettre dans un nouvel environnement
        val newEnv = env ++ params.zip(args)
        eval(newEnv, body)

      case _ =>
        throw new Invalid("Call on non-function")
    } 
  }


def binop(o:BinOp.T,r1:Result,r2:Result) : Result = {
  val msg = "Binop argument"
  val n1 = getInt(r1,msg)
  val n2 = getInt(r2,msg)
  if (BinOp.isArith(o))
    RInt(IntOp.eval(BinOp.toArith(o),n1,n2))
  else
    RBool(CompOp.eval(BinOp.toCmp(o),n1,n2))
}

def prim(p:PrimOp.T,args:List[Result]) : Result =
 (p,args) match {
   case (Printint,List(RInt(n))) => allPrints = n.toString :: allPrints; RUnit
   case (Printstr,List(RStr(s))) => allPrints = s :: allPrints; RUnit
   case (Cat, RStr(s1) :: RStr(s2) :: Nil) => RStr(s1 + s2) 
   case (Tuple, args) => {
    val addr = memsize
    memsize += 1
    mem(addr) = args.toArray
    RBlk(addr)
   }
   case (New, List(RInt(size))) => {
    val addr = memsize
    memsize += 1
    mem(addr) = Array.fill(size)(RUnit)
    RBlk(addr)
   }
   case (Get, RBlk(a) :: RInt(i) :: Nil) => mem.get(a) match {
    case Some(block) =>
      if (i < 0 || i >= block.length)
        throw new Invalid("Index out of bounds")
      block(i)
    case None =>
      throw new Invalid("Invalid address")
  }
   case (Set, RBlk(a) :: RInt(i) :: v :: Nil) => mem.get(a) match {
    case Some(block) =>
      if (i < 0 || i >= block.length)
        throw new Invalid("Index out of bounds")
      block(i) = v
      RUnit
    case None =>
      throw new Invalid("Invalid address")
  }
   case _ => throw new Invalid("Unsupported primitive call (TODO ? bad arg ?)")
 }

}