/* This module implements the compilation from Anfix to Kontix */

package trac.transl

object Anfix2Kontix {

import trac._
import trac.anfix.{AST=>S}
import trac.kontix.{AST=>T}


var cpt  = 0
def fresh(): String = { cpt += 1; "k" + cpt }

// Accumulateur de définitions de continuations
var conts: List[T.Definition] = Nil

// Variables libres
def freeVars(e: S.Expr): Set[String] = e match {
  case S.Simple(s) => freeVarsSimp(s)
  case S.Let(id, e1, e2) => freeVars(e1) ++ (freeVars(e2) - id)
  case S.If((_, a, b), e2, e3) => freeVarsSimp(a) ++ freeVarsSimp(b) ++ freeVars(e2) ++ freeVars(e3)
  case S.Op(_, e1, e2) => freeVarsSimp(e1) ++ freeVarsSimp(e2)
  case S.Prim(_, args) => args.flatMap(freeVarsSimp).toSet
  case S.Call(f, args) => freeVarsSimp(f) ++ args.flatMap(freeVarsSimp).toSet
}

// Variables libres dans une expression Kontix (TailExpr)
def freeVarsT(e: T.TailExpr): Set[String] = e match {
  case T.Let(id, e1, e2)       => freeVarsB(e1) ++ (freeVarsT(e2) - id)
  case T.If(_, e1, e2)         => freeVarsT(e1) ++ freeVarsT(e2)
  case T.Call(f, args)         => freeVarsB(f) ++ args.flatMap(freeVarsB).toSet
  case T.Ret(e)                => freeVarsB(e)
  case T.PushCont(_, saves, e) => saves.toSet ++ freeVarsT(e)
}

def freeVarsB(e: T.BasicExpr): Set[String] = e match {
  case T.Var(id)         => Set(id)
  case T.Fun(_)          => Set()
  case T.Num(_)          => Set()
  case T.Str(_)          => Set()
  case T.BLet(id, e1, e2) => freeVarsB(e1) ++ (freeVarsB(e2) - id)
  case T.BIf(_, e1, e2)  => freeVarsB(e1) ++ freeVarsB(e2)
  case T.Op(_, e1, e2)   => freeVarsB(e1) ++ freeVarsB(e2)
  case T.Prim(_, args)   => args.flatMap(freeVarsB).toSet
}

def freeVarsSimp(e: S.SimplExpr): Set[String] = e match {
  case S.Var(id) => Set(id)
  case _ => Set()
}

// Détection d'appel de fonction 
def containsCall(e: S.Expr): Boolean = e match {
  case S.Call(_, _) => true
  case S.Let(_, e1, e2) => containsCall(e1) || containsCall(e2)
  case S.If(_, e1, e2)  => containsCall(e1) || containsCall(e2)
  case _ => false
}

// Comparaisons
def tradComp(c: S.Comparison): T.Comparison = c match {
  case (cop, e1, e2) => (cop, transBasic(e1), transBasic(e2))
}

// Point d'entrée
def trans(p: S.Program): T.Program = {
  cpt   = 0
  conts = Nil

  // 1. Traduire les fonctions (remplit conts avec leurs continuations)
  val funs = p.collect { case d: S.Def => transDef(d) }

  // 2. Traduire le main (remplit conts avec les continuations du toplevel)
  val vals = p.collect { case v: S.Val => v }
  val main = vals.foldRight[T.TailExpr](T.Ret(T.Num(0))) {
    case (S.Val(id, e), acc) => transVal(id, e, acc)
  }

  T.Program(funs ++ conts, main)
}

// Val du toplevel 

/* transVal(id, e, cont) :
 *   Lie id au résultat de e, puis continue avec cont (déjà une TailExpr).
 *   Si e contient un Call, on crée des continuations via transLetWithCallT.
 *   Sinon, un simple T.Let suffit. */
def transVal(id: String, e: S.Expr, cont: T.TailExpr): T.TailExpr = {
  if (containsCall(e)) transLetWithCallT(id, e, cont)
  else T.Let(id, transBasicExpr(e), cont)
}

// Définitions
def transDef(d: S.Definition): T.Definition = d match {
  case S.Def(fid, args, e) => T.DefFun(fid, args, transTail(e))
  case _ => throw new Invalid("not a def")
}

// Expressions en position terminale
def transTail(e: S.Expr): T.TailExpr = e match {
  case S.Simple(s) => T.Ret(transBasic(s))
  case S.Op(o, e1, e2) => T.Ret(T.Op(o, transBasic(e1), transBasic(e2)))
  case S.Prim(o, args) => T.Ret(T.Prim(o, args.map(transBasic)))
  case S.Call(f, args) => T.Call(transBasic(f), args.map(transBasic))
  case S.If(c, e1, e2) => T.If(tradComp(c), transTail(e1), transTail(e2))
  case S.Let(id, e1, e2) if containsCall(e1) => transLetWithCall(id, e1, e2)
  case S.Let(id, e1, e2) => T.Let(id, transBasicExpr(e1), transTail(e2))
}

// Expressions en position non-terminale (BasicExpr)
def transBasicExpr(e: S.Expr): T.BasicExpr = e match {
  case S.Simple(s) => transBasic(s)
  case S.Op(o, e1, e2) => T.Op(o, transBasic(e1), transBasic(e2))
  case S.Prim(p, args) => T.Prim(p, args.map(transBasic))
  case S.If(c, e1, e2) => T.BIf(tradComp(c), transBasicExpr(e1), transBasicExpr(e2))
  case S.Let(id, e1, e2) => T.BLet(id, transBasicExpr(e1), transBasicExpr(e2))
}

// Expressions atomiques
def transBasic(e: S.SimplExpr): T.BasicExpr = e match {
  case S.Num(n) => T.Num(n)
  case S.Str(s) => T.Str(s)
  case S.Fun(fid) => T.Fun(fid)
  case S.Var(id) => T.Var(id)
}

// transLetWithCall : suite exprimée en S.Expr

/* Traduit let id = e1 in e2 quand e1 contient un Call,
 * avec e2 encore en S.Expr (on est à l'intérieur d'une fonction). */
def transLetWithCall(id: String, e1: S.Expr, e2: S.Expr): T.TailExpr = e1 match {
  case S.Call(f, args) =>
    val k = fresh()
    val r = fresh()
    val fv = (freeVars(e2) - id).toList
    val body = T.Let(id, T.Var(r), transTail(e2))  // évalué AVANT conts ::=
    conts ::= T.DefCont(k, fv, r, body)
    T.PushCont(k, fv, T.Call(transBasic(f), args.map(transBasic)))

  case S.Let(mid, me1, me2) if containsCall(me1) =>
    transLetWithCall(mid, me1, S.Let(id, me2, e2))

  case S.Let(mid, me1, me2) =>
    T.Let(mid, transBasicExpr(me1), transLetWithCall(id, me2, e2))

  case S.If(c, et, ef) =>
    T.If(tradComp(c),transLetWithCall(id, et, e2),transLetWithCall(id, ef, e2))

  // Cas sans Call : e1 est une expression pure
  case _ =>
    T.Let(id, transBasicExpr(e1), transTail(e2))
}

// transLetWithCallT : suite déjà en T.TailExpr

/* Même logique que transLetWithCall, mais la suite cont est déjà une T.TailExpr.
 * Utilisé par transVal où cont vient du foldRight. */

def transLetWithCallT(id: String, e1: S.Expr, cont: T.TailExpr): T.TailExpr = e1 match {
  case S.Call(f, args) =>
    val k    = fresh()
    val r    = fresh()
    val fv   = (freeVarsT(cont) - id).toList  // Calculer les variables libres
    val body = T.Let(id, T.Var(r), cont)  // évalué AVANT conts ::=
    conts ::= T.DefCont(k, fv, r, body)
    T.PushCont(k, fv, T.Call(transBasic(f), args.map(transBasic)))

  case S.Let(mid, me1, me2) if containsCall(me1) =>
    transLetWithCallT(mid, me1, transLetWithCallT(id, me2, cont))

  case S.Let(mid, me1, me2) =>
    T.Let(mid, transBasicExpr(me1), transLetWithCallT(id, me2, cont))

  case S.If(c, et, ef) =>
    T.If(tradComp(c),transLetWithCallT(id, et, cont),transLetWithCallT(id, ef, cont))

  // Cas sans Call : e1 est une expression pure (Simple, Op, Prim)
  // → on lie id à sa valeur et on continue avec cont
  case _ =>
    T.Let(id, transBasicExpr(e1), cont)
}

}
