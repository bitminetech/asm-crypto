import Proofs.KzgRecoverCellsAndKzgProofs.X86ProductBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Path)
open Transform (Log)

attribute [local irreducible] args launch target

open Pointwise (Stage)
open FactorCall (Keep)

structure Same (p : Stage) (s u : Cpu) : Prop where
  stack : s.regs.get .rsp = u.regs.get .rsp
  first : left p s = left p u
  second : right p s = right p u
  output : dest s = dest u

variable {c : Context} {s t u : Cpu} {xs log : Log}

structure Site (p : Stage) (c : Context) (s : Cpu) where
  ready : Ready c p s
  call : Multiply.Call (target c p)
  machine : call.cpu = launch c p s
  auth : call.authority = c.auth

structure Ran {p : Stage} {c : Context} {s : Cpu} (j : Site p c s) (xs log : Log) (t : Cpu) : Prop where
  path : Path c s xs (launch c p s)
  count : xs.length ≤ 6
  body : Multiply.Run j.call log
  output : t = Multiply.out j.call.cpu

variable {p : Stage} {j : Site p c s}

theorem Ran.back (h : Ran j xs log t) :
    t.rip = resume c p ∧ Keep s t := by
  have ret := Multiply.back j.call h.body
  rw [← h.output,j.machine] at ret
  exact j.ready.returned ret

theorem Ran.bound (h : Ran j xs log t) : xs.length + log.length ≤ 6 + Multiply.cost :=
  Nat.add_le_add h.count h.body.length.le

theorem Site.pair (a : Site p c s) (b : Site p c u) (same : Same p s u) :
    ∃ xs log t v, Ran a xs log t ∧ Ran b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready same.stack
  have pub := a.ready.public b.ready same.stack same.first same.second same.output
  rw [← a.machine,← b.machine] at pub
  obtain ⟨sp,input,operand,_,dest⟩ := pub
  obtain ⟨log,left,right⟩ := Multiply.pair a.call b.call sp input operand
    dest
  exact ⟨xs,log,Multiply.out a.call.cpu,Multiply.out b.call.cpu,⟨path,count,left,rfl⟩,⟨other,count,right,rfl⟩⟩

#print axioms Ran.back
#print axioms Ran.bound
#print axioms Site.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
