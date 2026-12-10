import Proofs.BlsG1Mul.RISCVStandardCodeState

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsFpNeg.ARM64 (readWords)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem add_code_preserved_generic (entry s t old new : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (oldMem : old.mem = s.mem) (newMem : new.mem = t.mem)
    (oldStack : activeStack old = activeStack s) (stack : activeStack new = activeStack old)
    (pc : new.pc = old.pc)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (placed : Crypto.BlsG1Add.Standard.RISCV64.Placed new new)
    (code : AddCode old) : AddCode new := by
  have region (op) : Crypto.BlsG1Add.Standard.RISCV64.poolRegion new op =
      Crypto.BlsG1Add.Standard.RISCV64.poolRegion old op := by
    cases op <;> simp only [Crypto.BlsG1Add.Standard.RISCV64.poolRegion, pc]
  have one : Crypto.BlsG1Add.Standard.RISCV64.oneRegion new =
      Crypto.BlsG1Add.Standard.RISCV64.oneRegion old := by
    simp only [Crypto.BlsG1Add.Standard.RISCV64.oneRegion, pc]
  have extent (r) : Crypto.BlsG1Add.Standard.RISCV64.extent new r =
      Crypto.BlsG1Add.Standard.RISCV64.extent old r := by
    cases r <;> simp only [Crypto.BlsG1Add.Standard.RISCV64.extent,
      Crypto.BlsG1Add.Standard.RISCV64.Image.addr, pc]
  refine { placed := placed
           poolValid := ?_
           oneValid := ?_
           codeValid := ?_
           stackPool := ?_
           stackOne := ?_
           stackCode := ?_
           readPool := ?_
           readOne := ?_
           oneMatches := ?_
           modulusMatches := ?_
           inverseMatches := ?_ }
  · intro op; rw [region]; exact code.poolValid op
  · rw [one]; exact code.oneValid
  · intro r; rw [extent]; exact code.codeValid r
  · intro op; rw [stack, region]; exact code.stackPool op
  · rw [stack, one]; exact code.stackOne
  · intro r; rw [stack, extent]; exact code.stackCode r
  · intro op i aligned fits
    rw [region, newMem]
    apply run.keeps_access
    rw [← oldMem]
    exact code.readPool op i aligned (by simpa only [region] using fits)
  · intro i aligned fits
    rw [one, newMem]
    apply run.keeps_access
    rw [← oldMem]
    exact code.readOne i aligned (by simpa only [one] using fits)
  · rw [one, newMem]
    have sep : (activeStack s).Disjoint (Crypto.BlsG1Add.Standard.RISCV64.oneRegion old) := by
      rw [← oldStack]; exact code.stackOne
    have value := shared_words_preserved s t _ code.oneValid sep frame (by change 48 ≤ 48; decide)
    rw [value, ← oldMem]
    exact code.oneMatches
  · intro op
    rw [region, newMem]
    have sep : (activeStack s).Disjoint (Crypto.BlsG1Add.Standard.RISCV64.poolRegion old op) := by
      rw [← oldStack]; exact code.stackPool op
    have value := shared_words_preserved s t _ (code.poolValid op) sep frame
      (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)
    rw [value, ← oldMem]
    exact code.modulusMatches op
  · rw [region, newMem]
    have sep : (activeStack s).Disjoint (Crypto.BlsG1Add.Standard.RISCV64.poolRegion old .mul) := by
      rw [← oldStack]; exact code.stackPool .mul
    have value := shared_word_preserved s t _ (code.poolValid .mul) sep frame 48
      (by change 48 + 8 ≤ 56; decide)
    rw [value, ← oldMem]
    exact code.inverseMatches

#print axioms add_code_preserved_generic
end Crypto.BlsG1Mul.Standard.RISCV64
