import Proofs.BlsG1Mul.RISCVStandardBitSaved
import Proofs.P256PointMul.RISCVSelectRound

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.P256.PointMul.RISCV64 (scalarLimb)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def scalarRegion (s : CPU) : Region := ⟨s.reg 18#5, 32⟩

structure SelectionResources (s : CPU) : Prop where
  scalarRead : Readable s.mem (scalarRegion s)
  scalarAligned : (s.reg 18#5).toNat % 8 = 0
  pointRead : Readable s.mem (inputRegion s)
  pointAligned : (s.reg 20#5).toNat % 8 = 0
  pointAway : (activeStack s).Disjoint (inputRegion s)
  scalarAway : (activeStack s).Disjoint (scalarRegion s)

theorem selection_grants (s : CPU) (work : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (res : SelectionResources s) (i : Fin 256) :
    (Access.read (scalarLimb s i) .double).permitted s.mem = true ∧
    (scratchRegion s).Valid ∧ (inputRegion s).Valid ∧
    (scratchRegion s).Disjoint (inputRegion s) ∧
    ∀ j < 18,
      (Access.read (s.reg 2#5 + 144#64 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true ∧
      (Access.read (s.reg 20#5 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 2#5 + 144#64 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true := by
  have shape := workspace_shape s work.valid
  have al := workspace_alignment s sp
  have scratch : scratchRegion s = addend s := rfl
  have apart : (scratchRegion s).Disjoint (inputRegion s) := by
    rw [scratch]
    intro p both
    exact res.pointAway p ⟨addend_inside s work.valid p both.1, both.2⟩
  have scalar : (Access.read (scalarLimb s i) .double).permitted s.mem = true := by
    apply Crypto.P256.PointAdd.RISCV64.read64_granted _ _ res.scalarRead res.scalarAligned
    · omega
    · change 8 * (i.val / 64) + 8 ≤ 32
      have := i.isLt
      omega
  refine ⟨scalar, scratch ▸ shape.addendValid, res.pointRead.valid, apart, ?_⟩
  intro j hj
  have fit : 8 * j + 8 ≤ 144 := by omega
  have windows := workspace_windows s work sp
  have rd := windows.addendRead (8 * j) (by omega) fit
  have wr := windows.addendWrite (8 * j) (by omega) fit
  have pt := Crypto.P256.PointAdd.RISCV64.read64_granted s.mem (inputRegion s)
    res.pointRead res.pointAligned (8 * j) (by omega) fit
  exact ⟨by simpa [addend, Crypto.BlsG1Double.pointRegion] using rd,
    by simpa [inputRegion] using pt,
    by simpa [addend, Crypto.BlsG1Double.pointRegion] using wr⟩

#print axioms selection_grants
end Crypto.BlsG1Mul.Standard.RISCV64
