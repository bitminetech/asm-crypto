import Proofs.KzgRecoverCellsAndKzgProofs.X86PointBegin

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

theorem Head.next (h : Head p c l v u ys 8192 s) :
    Spectral.Data p.next l v u ys s := by
  have values := h.buffers.current
  rw [Pointwise.last] at values
  have ext : Spectral.values p.next s = (area l v .extended).base := by
    cases p <;> change s.regs.get .r13 + 262144#64 = _
    all_goals rw [h.work,Arena.base];rfl
  refine ⟨h.toCore,?_,?_,?_⟩
  · cases p <;> exact ext
  · cases p
    · change s.regs.get .r13 + 524288#64 = _
      rw [h.work,Arena.base];rfl
    · exact h.ptr.roots rfl
  · cases p <;> exact values

structure Permit (p : Stage) (c : Context) (l : Layout) (v : Input) (u : Cpu)
    (ys : List CosetEvals) (s : Cpu) : Prop where
  init : Access p c .init s
  rights : Rights p c l v u ys (move p .init s)

structure Run (p : Stage) (c : Context) (l : Layout) (v : Input) (s : Cpu)
    (xs : Log) (es : List Trace) (t : Cpu) : Prop where
  first : Path c s xs (move p .init s)
  rounds : Trail p c l v (move p .init s) 8192 es t

def cost := 2 + 8192 * bound
attribute [local irreducible] move bound steps

theorem Permit.paired (a : Permit p c l v u ys s) (b : Permit p c l v w ys t)
    (h : Begin p c l v u ys s) (g : Begin p c l v w ys t)
    (st : (stack u).body = (stack w).body) :
    ∃ xs es r z, Run p c l v s xs es r ∧ Run p c l v t xs es z ∧
      Head p c l v u ys 8192 r ∧ Head p c l v w ys 8192 z ∧ xs.length + steps es ≤ cost := by
  obtain ⟨es,r,z,f,d,left,right,n⟩ := Rights.paired a.rights b.rights st h.init g.init
  have first := a.init.path h.pc
  have second := b.init.path g.pc
  rw [← h.trace g st] at second
  refine ⟨_,_,_,_,⟨first,f⟩,⟨second,d⟩,left,right,Nat.add_le_add ?_ n⟩
  cases p <;> exact of_decide_eq_true rfl

#print axioms Head.next
#print axioms Permit.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
