import Proofs.KzgRecoverCellsAndKzgProofs.X86ProductCopyIter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.ProductCopy
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed)
open Transform (Log)
open Pointwise (Stage)
open FactorCall (Keep)
open Transfer (Fits Copied)
open Crypto.X86_64 (byteView)

def after (c : Context) (b : Stage) := c.base + (BitVec.ofNat 64 (offset b) + 27#64)

structure At (b : Stage) (c : Context) (p q : Address) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset b)
  image : Installed c s
  input : s.regs.get .r13 + 1582112#64 = p
  dest : s.regs.get .rdi = q
  live : s.ms = none
  access : Ready c s moves

structure Result (b : Stage) (c : Context) (p q : Address) (s : Cpu) (xs : Log) (t : Cpu) : Prop where
  path : Walk c s xs t
  keep : Keep s t
  pc : t.rip = after c b
  data : Copied p q 32 (byteView s.mem) (byteView t.mem)
  length : xs.length = 4
  image : Installed c t

variable {b : Stage} {c : Context} {p q : Address} {s t : Cpu}
attribute [local irreducible] copied

theorem At.move (h : At b c p q s) (fit : Fits p q 32) :
    Result b c p q s (trace moves s) (copied s) := by
  have step := replay (off := offset b) (linked c.adx b) h.pc h.image h.access
  have effect' : X86.run moves s = copied s := effect _ h.live
  rw [effect'] at step
  obtain ⟨keep,pc⟩ := registers s
  refine ⟨step.1,keep,?_,?_,rfl,step.2⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · have mem : byteView (copied s).mem =
        Crypto.Kzg.VerifyCellKzgProofBatch.Totals.copied (byteView s.mem) p q := by
      rw [← h.input,← h.dest] at fit ⊢
      exact memory _ fit.srcValid fit.dstValid fit.separate
    rw [mem]
    exact Short.copiedBytes fit _

theorem At.paired (h : At b c p q s) (g : At b c p q t) (fit : Fits p q 32) :
    ∃ xs m n, Result b c p q s xs m ∧ Result b c p q t xs n := by
  have eq := same_trace s t h.live g.live (h.pc.trans g.pc.symm)
    (by have eq := h.input.trans g.input.symm; bv_omega) (h.dest.trans g.dest.symm)
  exact ⟨_,_,_,h.move fit,eq.symm ▸ g.move fit⟩

#print axioms At.move
#print axioms At.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.ProductCopy
