import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFactorBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Path)
open Transform (Log)

attribute [local irreducible] args launch target

structure Same (s u : CPU) : Prop where
  stack : s.reg 2 = u.reg 2
  h0 : s.reg 20 = u.reg 20
  h1 : s.reg 24 = u.reg 24
  h2 : s.reg 25 = u.reg 25
  h3 : s.reg 19 = u.reg 19

variable {c : Context} {s t u : CPU} {xs log : Log}

namespace Product

structure Site (zero : Bool) (c : Context) (s : CPU) where
  ready : Ready c (if zero then Step.last else Step.mul) s
  call : Multiply.Call (target c (if zero then Step.last else Step.mul))
  machine : call.cpu = launch c (if zero then Step.last else Step.mul) s

structure Ran {zero : Bool} {c : Context} {s : CPU} (j : Site zero c s) (xs log : Log) (t : CPU) : Prop where
  path : Path c s xs (launch c (if zero then Step.last else Step.mul) s)
  count : xs.length ≤ 9
  body : Multiply.Run j.call log
  output : t = Multiply.out j.call.cpu

variable {zero : Bool} {j : Site zero c s}

theorem Ran.back (h : Ran j xs log t) :
    t.pc = c.base + (if zero then 630#64 else 578#64) ∧ Keep s t := by
  have ret := Multiply.back j.call h.body
  rw [← h.output,j.machine] at ret
  cases zero <;> exact j.ready.returned ret.1 ret.2.1 ret.2.2

theorem Ran.bound (h : Ran j xs log t) : xs.length + log.length ≤ 9 + Multiply.cost :=
  Nat.add_le_add h.count h.body.length.le

theorem Site.pair (a : Site zero c s) (b : Site zero c u) (same : Same s u) :
    ∃ xs log t v, Ran a xs log t ∧ Ran b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready
  have pub := a.ready.public b.ready same.stack same.h0 same.h1 same.h2 same.h3
  rw [← a.machine,← b.machine] at pub
  obtain ⟨sp,input,operand,link,dest⟩ := pub
  obtain ⟨log,left,right⟩ := Multiply.pair a.call b.call sp input operand
    (dest (by cases zero <;> intro h <;> contradiction)) link
  exact ⟨xs,log,Multiply.out a.call.cpu,Multiply.out b.call.cpu,⟨path,count,left,rfl⟩,⟨other,count,right,rfl⟩⟩

end Product

namespace Minus

structure Site (c : Context) (s : CPU) where
  ready : Ready c .sub s
  call : Subtract.Call (target c .sub)
  machine : call.cpu = launch c .sub s

structure Ran {c : Context} {s : CPU} (j : Site c s) (xs log : Log) (t : CPU) : Prop where
  path : Path c s xs (launch c .sub s)
  count : xs.length ≤ 9
  body : Subtract.Run j.call log
  output : t = Subtract.out j.call.cpu

variable {j : Site c s}

theorem Ran.back (h : Ran j xs log t) :
    t.pc = c.base + 604#64 ∧ Keep s t := by
  have ret := Subtract.back j.call
  rw [← h.output,j.machine] at ret
  exact j.ready.returned ret.1 ret.2.1 ret.2.2

theorem Ran.bound (h : Ran j xs log t) : xs.length + log.length ≤ 9 + Subtract.cost :=
  Nat.add_le_add h.count h.body.length.le

theorem Site.pair (a : Site c s) (b : Site c u) (same : Same s u) :
    ∃ xs log t v, Ran a xs log t ∧ Ran b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready
  have pub := a.ready.public b.ready same.stack same.h0 same.h1 same.h2 same.h3
  rw [← a.machine,← b.machine] at pub
  obtain ⟨sp,input,operand,link,dest⟩ := pub
  obtain ⟨log,left,right⟩ := Subtract.pair a.call b.call sp input operand
    (dest (by intro h; contradiction)) link
  exact ⟨xs,log,Subtract.out a.call.cpu,Subtract.out b.call.cpu,⟨path,count,left,rfl⟩,⟨other,count,right,rfl⟩⟩

end Minus

namespace Constant

structure Site (c : Context) (s : CPU) where
  ready : Ready c .neg s
  call : Negate.Call (target c .neg)
  machine : call.cpu = launch c .neg s

structure Ran {c : Context} {s : CPU} (j : Site c s) (xs log : Log) (t : CPU) : Prop where
  path : Path c s xs (launch c .neg s)
  count : xs.length ≤ 9
  body : Negate.Run j.call log
  output : t = Negate.out j.call.cpu

variable {j : Site c s}

theorem Ran.back (h : Ran j xs log t) :
    t.pc = c.base + 648#64 ∧ Keep s t := by
  have ret := Negate.back j.call
  rw [← h.output,j.machine] at ret
  exact j.ready.returned ret.1 ret.2.1 ret.2.2

theorem Ran.bound (h : Ran j xs log t) : xs.length + log.length ≤ 9 + 64 :=
  Nat.add_le_add h.count h.body.length

theorem Site.pair (a : Site c s) (b : Site c u) (same : Same s u) :
    ∃ xs log t v, Ran a xs log t ∧ Ran b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready
  have pub := a.ready.public b.ready same.stack same.h0 same.h1 same.h2 same.h3
  rw [← a.machine,← b.machine] at pub
  obtain ⟨sp,input,operand,link,_⟩ := pub
  obtain ⟨log,left,right⟩ := Negate.pair a.call b.call sp input operand link
  exact ⟨xs,log,Negate.out a.call.cpu,Negate.out b.call.cpu,⟨path,count,left,rfl⟩,⟨other,count,right,rfl⟩⟩

end Constant

#print axioms Product.Ran.back
#print axioms Product.Ran.bound
#print axioms Product.Site.pair
#print axioms Minus.Ran.back
#print axioms Minus.Ran.bound
#print axioms Minus.Site.pair
#print axioms Constant.Ran.back
#print axioms Constant.Ran.bound
#print axioms Constant.Site.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
