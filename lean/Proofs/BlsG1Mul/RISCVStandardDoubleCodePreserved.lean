import Proofs.BlsG1Mul.RISCVStandardAnchorFacts

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsFpNeg.ARM64 (readWords)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_code_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (code : CodeState entry s) : DoubleCode (doubleAnchor entry t) := by
  let old := doubleAnchor entry s
  let new := doubleAnchor entry t
  have stackEq : activeStack new = activeStack old := by
    rw [show activeStack new = activeStack t from double_anchor_stack entry t,
      show activeStack old = activeStack s from double_anchor_stack entry s]
    unfold activeStack
    rw [stack]
  have region (op) : Crypto.BlsG1Double.Standard.RISCV64.poolRegion new op =
      Crypto.BlsG1Double.Standard.RISCV64.poolRegion old op := by
    cases op <;> rfl
  have extent (r) : Crypto.BlsG1Double.Standard.RISCV64.extent new r =
      Crypto.BlsG1Double.Standard.RISCV64.extent old r := by
    cases r <;> rfl
  have valid := run.keeps_code code.loaded
  have grants := image_grants_preserved entry s t run code.grants
  have vn : Crypto.RISCV64.Linked.Loaded (imagesAt entry) new.mem := by
    rw [show new.mem = t.mem from double_anchor_mem entry t]
    exact valid
  have gn : ImageGrants entry new := by
    refine ⟨?_, grants.even⟩
    intro r
    rw [show new.mem = t.mem from double_anchor_mem entry t]
    exact grants.executable r
  have placed : Crypto.BlsG1Double.Standard.RISCV64.Placed new new :=
    double_placement entry new rfl vn gn
  refine { placed := placed
           poolValid := ?_
           codeValid := ?_
           stackPool := ?_
           stackCode := ?_
           readPool := ?_
           modulusMatches := ?_
           inverseMatches := ?_ }
  · intro op; rw [region]; exact code.double.poolValid op
  · intro r; rw [extent]; exact code.double.codeValid r
  · intro op; rw [stackEq, region]; exact code.double.stackPool op
  · intro r; rw [stackEq, extent]; exact code.double.stackCode r
  · intro op i aligned fits
    rw [region]
    exact run.keeps_access _ (code.double.readPool op i aligned (by simpa only [region] using fits))
  · intro op
    rw [region]
    have value := shared_words_preserved s t _ (code.double.poolValid op)
      (code.double.stackPool op) frame (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)
    exact value.trans (code.double.modulusMatches op)
  · rw [region]
    have value := shared_word_preserved s t _ (code.double.poolValid .mul)
      (code.double.stackPool .mul) frame 48 (by change 48 + 8 ≤ 56; decide)
    exact value.trans code.double.inverseMatches

#print axioms double_code_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
