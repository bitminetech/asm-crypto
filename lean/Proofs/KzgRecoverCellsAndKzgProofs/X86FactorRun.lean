import Proofs.KzgRecoverCellsAndKzgProofs.X86FactorBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Path)
open Transform (Log)

attribute [local irreducible] args launch target

structure Same (s u : Cpu) : Prop where
  stack : s.regs.get .rsp = u.regs.get .rsp
  h0 : s.regs.get .r13 = u.regs.get .r13
  h1 : s.regs.get .r12 = u.regs.get .r12
  h2 : s.mem.readSize .q (s.regs.get .rsp + 16#64) = u.mem.readSize .q (u.regs.get .rsp + 16#64)

variable {c : Context} {s t u : Cpu} {xs log : Log}

namespace Product

structure Site (zero : Bool) (c : Context) (s : Cpu) where
  ready : Ready c (if zero then Step.last else Step.mul) s
  call : Multiply.Call (target c (if zero then Step.last else Step.mul))
  machine : call.cpu = launch c (if zero then Step.last else Step.mul) s
  auth : call.authority = c.auth

structure Ran {zero : Bool} {c : Context} {s : Cpu} (j : Site zero c s) (xs log : Log) (t : Cpu) : Prop where
  path : Path c s xs (launch c (if zero then Step.last else Step.mul) s)
  count : xs.length ≤ 6
  body : Multiply.Run j.call log
  output : t = Multiply.out j.call.cpu

variable {zero : Bool} {j : Site zero c s}

theorem Ran.back (h : Ran j xs log t) :
    t.rip = c.base + (if zero then 751#64 else 688#64) ∧ Keep s t := by
  have ret := Multiply.back j.call h.body
  rw [← h.output,j.machine] at ret
  cases zero <;> exact j.ready.returned ret

theorem Ran.bound (h : Ran j xs log t) : xs.length + log.length ≤ 6 + Multiply.cost :=
  Nat.add_le_add h.count h.body.length.le

theorem Site.pair (a : Site zero c s) (b : Site zero c u) (same : Same s u) :
    ∃ xs log t v, Ran a xs log t ∧ Ran b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready same.stack
  have pub := a.ready.public b.ready same.stack same.h0 same.h1 same.h2
  rw [← a.machine,← b.machine] at pub
  obtain ⟨sp,input,operand,_,dest⟩ := pub
  obtain ⟨log,left,right⟩ := Multiply.pair a.call b.call sp input operand
    (dest (by cases zero <;> intro h <;> contradiction))
  exact ⟨xs,log,Multiply.out a.call.cpu,Multiply.out b.call.cpu,⟨path,count,left,rfl⟩,⟨other,count,right,rfl⟩⟩

end Product

namespace Minus

structure Site (c : Context) (s : Cpu) where
  ready : Ready c .sub s
  call : Subtract.Call (target c .sub)
  machine : call.cpu = launch c .sub s
  auth : call.authority = c.auth

structure Ran {c : Context} {s : Cpu} (j : Site c s) (xs log : Log) (t : Cpu) : Prop where
  path : Path c s xs (launch c .sub s)
  count : xs.length ≤ 6
  body : Subtract.Run j.call log
  output : t = Subtract.out j.call.cpu

variable {j : Site c s}

theorem Ran.back (h : Ran j xs log t) :
    t.rip = c.base + 721#64 ∧ Keep s t := by
  have ret := Subtract.back j.call
  rw [← h.output,j.machine] at ret
  exact j.ready.returned ret

theorem Ran.bound (h : Ran j xs log t) : xs.length + log.length ≤ 6 + Subtract.cost :=
  Nat.add_le_add h.count h.body.length.le

theorem Site.pair (a : Site c s) (b : Site c u) (same : Same s u) :
    ∃ xs log t v, Ran a xs log t ∧ Ran b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready same.stack
  have pub := a.ready.public b.ready same.stack same.h0 same.h1 same.h2
  rw [← a.machine,← b.machine] at pub
  obtain ⟨sp,input,operand,_,dest⟩ := pub
  obtain ⟨log,left,right⟩ := Subtract.pair a.call b.call sp input operand
    (dest (by intro h; contradiction))
  exact ⟨xs,log,Subtract.out a.call.cpu,Subtract.out b.call.cpu,⟨path,count,left,rfl⟩,⟨other,count,right,rfl⟩⟩

end Minus

namespace Constant

structure Site (c : Context) (s : Cpu) where
  ready : Ready c .neg s
  call : Negate.Call (target c .neg)
  machine : call.cpu = launch c .neg s
  auth : call.authority = c.auth

structure Ran {c : Context} {s : Cpu} (j : Site c s) (xs log : Log) (t : Cpu) : Prop where
  path : Path c s xs (launch c .neg s)
  count : xs.length ≤ 6
  body : Negate.Run j.call log
  output : t = Negate.out j.call.cpu

variable {j : Site c s}

theorem Ran.back (h : Ran j xs log t) :
    t.rip = c.base + 770#64 ∧ Keep s t := by
  have ret := Negate.back j.call
  rw [← h.output,j.machine] at ret
  exact j.ready.returned ret

theorem Ran.bound (h : Ran j xs log t) : xs.length + log.length ≤ 6 + 64 :=
  Nat.add_le_add h.count h.body.length

theorem Site.pair (a : Site c s) (b : Site c u) (same : Same s u) :
    ∃ xs log t v, Ran a xs log t ∧ Ran b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready same.stack
  have pub := a.ready.public b.ready same.stack same.h0 same.h1 same.h2
  rw [← a.machine,← b.machine] at pub
  obtain ⟨sp,input,operand,_,_⟩ := pub
  obtain ⟨log,left,right⟩ := Negate.pair a.call b.call sp input operand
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
