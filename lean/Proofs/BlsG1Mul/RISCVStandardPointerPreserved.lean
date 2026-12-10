import Proofs.BlsG1Mul.RISCVStandardLiteralResources

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem selection_pointers_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (stack : t.reg 2#5 = s.reg 2#5) (scalar : t.reg 18#5 = s.reg 18#5)
    (point : t.reg 20#5 = s.reg 20#5) (res : SelectionResources s) :
    SelectionResources t := by
  have st : activeStack t = activeStack s := by unfold activeStack; rw [stack]
  have sc : scalarRegion t = scalarRegion s := by unfold scalarRegion; rw [scalar]
  have pt : inputRegion t = inputRegion s := by unfold inputRegion; rw [point]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sc]; exact readable_preserved entry s t _ run res.scalarRead
  · rw [scalar]; exact res.scalarAligned
  · rw [pt]; exact readable_preserved entry s t _ run res.pointRead
  · rw [point]; exact res.pointAligned
  · rw [st, pt]; exact res.pointAway
  · rw [st, sc]; exact res.scalarAway

theorem literal_pointers_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (stack : t.reg 2#5 = s.reg 2#5) (literal : t.reg 21#5 = s.reg 21#5)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (res : LiteralResources s) : LiteralResources t := by
  have st : activeStack t = activeStack s := by unfold activeStack; rw [stack]
  have lt : literalRegion t = literalRegion s := by unfold literalRegion; rw [literal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt]; exact readable_preserved entry s t _ run res.readable
  · rw [literal]; exact res.aligned
  · rw [st, lt]; exact res.apart
  · rw [literal]
    exact shared_infinity_preserved s t _ res.readable.valid res.apart frame res.loaded

#print axioms selection_pointers_preserved
#print axioms literal_pointers_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
