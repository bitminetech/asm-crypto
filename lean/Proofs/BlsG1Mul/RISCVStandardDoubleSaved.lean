import Proofs.BlsG1Mul.RISCVStandardSavedShared
import Proofs.BlsG1Mul.RISCVStandardCodeState

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_code_saved_generic (entry s t old new : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (oldMem : old.mem = s.mem) (newMem : new.mem = t.mem)
    (stack : activeStack new = activeStack old) (pc : new.pc = old.pc)
    (frame : ∀ p, ¬(savedArea s).Contains p → t.mem.cells p = s.mem.cells p)
    (poolApart : ∀ op, (savedArea s).Disjoint (Crypto.BlsG1Double.Standard.RISCV64.poolRegion old op))
    (placed : Crypto.BlsG1Double.Standard.RISCV64.Placed new new)
    (code : DoubleCode old) : DoubleCode new := by
  have region (op) : Crypto.BlsG1Double.Standard.RISCV64.poolRegion new op =
      Crypto.BlsG1Double.Standard.RISCV64.poolRegion old op := by
    cases op <;> simp only [Crypto.BlsG1Double.Standard.RISCV64.poolRegion, pc]
  have extent (r) : Crypto.BlsG1Double.Standard.RISCV64.extent new r =
      Crypto.BlsG1Double.Standard.RISCV64.extent old r := by
    cases r <;> simp only [Crypto.BlsG1Double.Standard.RISCV64.extent,
      Crypto.BlsG1Double.Standard.RISCV64.Image.addr, pc]
  refine { placed := placed
           poolValid := ?_
           codeValid := ?_
           stackPool := ?_
           stackCode := ?_
           readPool := ?_
           modulusMatches := ?_
           inverseMatches := ?_ }
  · intro op; rw [region]; exact code.poolValid op
  · intro r; rw [extent]; exact code.codeValid r
  · intro op; rw [stack, region]; exact code.stackPool op
  · intro r; rw [stack, extent]; exact code.stackCode r
  · intro op i aligned fits
    rw [region, newMem]
    apply run.keeps_access
    rw [← oldMem]
    exact code.readPool op i aligned (by simpa only [region] using fits)
  · intro op
    rw [region, newMem]
    have value := saved_words_preserved s t _ (code.poolValid op) (poolApart op) frame
      (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)
    rw [value, ← oldMem]
    exact code.modulusMatches op
  · rw [region, newMem]
    have value := saved_word_preserved s t _ (code.poolValid .mul) (poolApart .mul) frame 48
      (by change 48 + 8 ≤ 56; decide)
    rw [value, ← oldMem]
    exact code.inverseMatches

#print axioms double_code_saved_generic
end Crypto.BlsG1Mul.Standard.RISCV64
