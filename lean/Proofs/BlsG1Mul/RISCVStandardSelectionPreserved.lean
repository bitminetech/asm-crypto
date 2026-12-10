import Proofs.BlsG1Mul.RISCVStandardSelectionResources

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem readable_preserved (entry s t : CPU) {events} (r : Region)
    (run : Replay (imagesAt entry) s events t) (old : Readable s.mem r) :
    Readable t.mem r := by
  refine ⟨old.valid, ?_⟩
  intro p hit
  have allowed : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using old.read p hit
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
    run.keeps_access (.read p .byte) allowed

theorem selection_resources_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t) (regs : LoopRegisters s t)
    (res : SelectionResources s) : SelectionResources t := by
  have stack : activeStack t = activeStack s := by unfold activeStack; rw [regs.stack]
  have scalar : scalarRegion t = scalarRegion s := by unfold scalarRegion; rw [regs.scalar]
  have point : inputRegion t = inputRegion s := by unfold inputRegion; rw [regs.point]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scalar]; exact readable_preserved entry s t _ run res.scalarRead
  · rw [regs.scalar]; exact res.scalarAligned
  · rw [point]; exact readable_preserved entry s t _ run res.pointRead
  · rw [regs.point]; exact res.pointAligned
  · rw [stack, point]; exact res.pointAway
  · rw [stack, scalar]; exact res.scalarAway

theorem selection_inputs_preserved (s t : CPU) (regs : LoopRegisters s t)
    (res : SelectionResources s)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p) :
    pointValue t.mem (t.reg 20#5) = pointValue s.mem (s.reg 20#5) ∧
    readLimbs t.mem (t.reg 18#5) = readLimbs s.mem (s.reg 18#5) := by
  have pt : pointValue t.mem (s.reg 20#5) = pointValue s.mem (s.reg 20#5) := by
    apply Crypto.BlsG1Add.Standard.RISCV64.point_agrees _ _ _ res.pointRead.valid
    intro p hit
    exact frame p (fun overlap => res.pointAway p ⟨overlap, hit⟩)
  have sc := Crypto.P256.PointLoad.read_limbs_on res.scalarRead.valid
    (fun p hit => frame p (fun overlap => res.scalarAway p ⟨overlap, hit⟩)) 0 (by change 0 + 32 ≤ 32; decide)
  rw [regs.point, regs.scalar]
  exact ⟨pt, by simpa [scalarRegion] using sc⟩

#print axioms selection_resources_preserved
#print axioms selection_inputs_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
