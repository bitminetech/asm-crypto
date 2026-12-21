import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchEffect

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

def reset (s : CPU) := out .reset s

variable {c : Context} {s t : CPU} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Block.At.reset_effect (h : Block.At c .reset s) :
    let u := reset s
    u.pc = c.base + BitVec.ofNat 64 (Block.offset .test) ∧ Arrays.Keep s u ∧
    u.mem = SearchSlots.step s.mem (s.reg 2) 0 ∧
    second u = second s ∧ row u = row s := by
  obtain ⟨pc,keep,mem,r⟩ := Block.reset_effect s
  refine ⟨?_,keep,?_,r⟩
  · rw [reset,pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [reset,mem]
    rfl

theorem Block.At.zero (h : Block.At c .reset s) :
    (reset s).mem = SearchSlots.step s.mem ((reset s).reg 2) 0 := by
  rw [h.reset_effect.2.1.1]
  exact h.reset_effect.2.2.1

theorem Block.At.paired_reset (h : Block.At c .reset s) (g : Block.At c .reset t)
    (stack : s.reg 2 = t.reg 2) :
    ∃ log, Path c s log (reset s) ∧ Path c t log (reset t) ∧ log.length = 1 :=
  h.paired g stack trivial

structure Run (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : CPU) : Prop where
  start : Block.At c .reset s
  walk : Walk c keys key (reset s)

def done (keys : Array KZGCommitment) (key : KZGCommitment) (s : CPU) :=
  searched keys key (reset s)

theorem Run.effect (h : Run c keys key s) :
    let u := done keys key s
    u.pc = c.base + 348#64 ∧ Arrays.Keep s u ∧
    u.mem = changes s.mem (reset s) keys key ∧
    second u = second s := by
  obtain ⟨pc,k,m,q⟩ := h.walk.effect h.start.zero
  exact ⟨pc,h.start.reset_effect.2.1.trans k,m,q.trans h.start.reset_effect.2.2.2.1⟩

theorem Run.paired (h : Run c keys key s) (g : Run c keys key t)
    (pub : Public keys (reset s) (reset t)) :
    ∃ log, Path c s log (done keys key s) ∧ Path c t log (done keys key t) ∧
      log.length = 1 + cost keys key := by
  have stack := h.start.reset_effect.2.1.1.symm.trans (pub.stack.trans g.start.reset_effect.2.1.1)
  obtain ⟨log,l,r,n⟩ := h.start.paired_reset g.start stack
  obtain ⟨trace,left,right,m⟩ := h.walk.paired g.walk pub l r
  exact ⟨_,left,right,by rw [m,n]⟩

#print axioms Block.At.reset_effect
#print axioms Run.effect
#print axioms Run.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
