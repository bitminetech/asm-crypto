import Proofs.KzgRecoverCellsAndKzgProofs.RISCVProductBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Path)
open Transform (Log)

attribute [local irreducible] args launch target

open Pointwise (Stage)
open FactorCall (Keep)

structure Same (p : Stage) (s u : CPU) : Prop where
  stack : s.reg 2 = u.reg 2
  first : left p s = left p u
  second : right p s = right p u
  output : dest s = dest u

variable {c : Context} {s t u : CPU} {xs log : Log}

structure Site (p : Stage) (c : Context) (s : CPU) where
  ready : Ready c p s
  call : Multiply.Call (target c p)
  machine : call.cpu = launch c p s

structure Ran {p : Stage} {c : Context} {s : CPU} (j : Site p c s) (xs log : Log) (t : CPU) : Prop where
  path : Path c s xs (launch c p s)
  count : xs.length ≤ 9
  body : Multiply.Run j.call log
  output : t = Multiply.out j.call.cpu

variable {p : Stage} {j : Site p c s}

theorem Ran.back (h : Ran j xs log t) :
    t.pc = resume c p ∧ Keep s t := by
  have ret := Multiply.back j.call h.body
  rw [← h.output,j.machine] at ret
  exact j.ready.returned ret.1 ret.2.1 ret.2.2

theorem Ran.bound (h : Ran j xs log t) : xs.length + log.length ≤ 9 + Multiply.cost :=
  Nat.add_le_add h.count h.body.length.le

theorem Site.pair (a : Site p c s) (b : Site p c u) (same : Same p s u) :
    ∃ xs log t v, Ran a xs log t ∧ Ran b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready
  have pub := a.ready.public b.ready same.stack same.first same.second same.output
  rw [← a.machine,← b.machine] at pub
  obtain ⟨sp,input,operand,link,dest⟩ := pub
  obtain ⟨log,left,right⟩ := Multiply.pair a.call b.call sp input operand
    dest link
  exact ⟨xs,log,Multiply.out a.call.cpu,Multiply.out b.call.cpu,⟨path,count,left,rfl⟩,⟨other,count,right,rfl⟩⟩

#print axioms Ran.back
#print axioms Ran.bound
#print axioms Site.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products
