import Proofs.BlsG1Mul.RISCVStandardSelectionPreserved

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.ARM64 (Readable)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def literalRegion (s : CPU) : Region := ⟨s.reg 21#5, 144⟩

structure LiteralResources (s : CPU) : Prop where
  readable : Readable s.mem (literalRegion s)
  aligned : (s.reg 21#5).toNat % 8 = 0
  apart : (activeStack s).Disjoint (literalRegion s)
  loaded : InfinityModelLoaded s.mem (s.reg 21#5)

theorem literal_grants (s : CPU) (work : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (res : LiteralResources s) :
    (scratchRegion s).Valid ∧ (literalRegion s).Valid ∧
    (scratchRegion s).Disjoint (literalRegion s) ∧
    ∀ j < 18,
      (Access.read (s.reg 21#5 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 2#5 + 144#64 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true := by
  have shape := workspace_shape s work.valid
  have scratch : scratchRegion s = addend s := rfl
  have apart : (scratchRegion s).Disjoint (literalRegion s) := by
    rw [scratch]
    intro p both
    exact res.apart p ⟨addend_inside s work.valid p both.1, both.2⟩
  refine ⟨scratch ▸ shape.addendValid, res.readable.valid, apart, ?_⟩
  intro j hj
  have fit : 8 * j + 8 ≤ 144 := by omega
  have wr := (workspace_windows s work sp).addendWrite (8 * j) (by omega) fit
  have rd := Crypto.P256.PointAdd.RISCV64.read64_granted s.mem (literalRegion s)
    res.readable res.aligned (8 * j) (by omega) fit
  exact ⟨by simpa [literalRegion] using rd,
    by simpa [addend, Crypto.BlsG1Double.pointRegion] using wr⟩

theorem literal_resources_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t) (regs : LoopRegisters s t)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (res : LiteralResources s) : LiteralResources t := by
  have stack : activeStack t = activeStack s := by unfold activeStack; rw [regs.stack]
  have literal : literalRegion t = literalRegion s := by unfold literalRegion; rw [regs.literal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [literal]; exact readable_preserved entry s t _ run res.readable
  · rw [regs.literal]; exact res.aligned
  · rw [stack, literal]; exact res.apart
  · rw [regs.literal]
    exact shared_infinity_preserved s t _ res.readable.valid res.apart frame res.loaded

#print axioms literal_grants
#print axioms literal_resources_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
