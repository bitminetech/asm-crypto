import Proofs.BlsG1Uncompress.RISCVSignStandardGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSignBit.RISCV64.StandardCall

structure SignStandardPlacement (base : Addr) (s : CPU) where
  room : 400 ≤ (s.reg 2#5).toNat
  upper : (s.reg 2#5).toNat + 200 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  workingRead : ∀ p, (signStandardWorking s).Contains p → s.mem.canRead p 1 = true
  workingWrite : ∀ p, (signStandardWorking s).Contains p → s.mem.canWrite p 1 = true
  returnAlign : (signStandardResume base).toNat % 2 = 0
  image : ∀ i : Image, loaded i.bytes (i.address (signStandardTarget base)) s
  imageValid : ∀ i : Image, (imageRegion (signStandardTarget base) i).Valid
  executable : ∀ i : Image, s.mem.canExec (i.address (signStandardTarget base)) (byteLength i.bytes + 2) = true
  imageAlign : ∀ i : Image, (i.address (signStandardTarget base)).toNat % 2 = 0
  constantsAlign : (constantsRegion (signStandardTarget base)).base.toNat % 8 = 0
  childConstantsAlign : (childConstantsRegion (signStandardTarget base)).base.toNat % 8 = 0
  constantsValid : (constantsRegion (signStandardTarget base)).Valid
  childConstantsValid : (childConstantsRegion (signStandardTarget base)).Valid
  sharedApart : ∀ p, ((∃ i, (imageRegion (signStandardTarget base) i).Contains p) ∨
    (constantsRegion (signStandardTarget base)).Contains p ∨ (childConstantsRegion (signStandardTarget base)).Contains p) →
    ¬(signStandardWorking s).Contains p
  readConstants : ∀ p, (constantsRegion (signStandardTarget base)).Contains p → s.mem.canRead p 1 = true
  readChildConstants : ∀ p, (childConstantsRegion (signStandardTarget base)).Contains p → s.mem.canRead p 1 = true
  constants : readLimbs s.mem (constantsRegion (signStandardTarget base)).base = Crypto.BlsFpNeg.modulusWords
  inverse : s.mem.read64 ((constantsRegion (signStandardTarget base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  childConstants : readLimbs s.mem (childConstantsRegion (signStandardTarget base)).base = Crypto.BlsFpNeg.modulusWords
  childInverse : s.mem.read64 ((childConstantsRegion (signStandardTarget base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputCanonical : (readLimbs s.mem (s.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus

attribute [local irreducible] signStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem sign_standard_caller {base : Addr} {s : CPU} (h : SignStandardPlacement base s) :
    StandardSignCaller (signStandardTarget base) (signStandardEntered base s) := by
  let actual := signStandardEntered base s
  have regs := sign_standard_entered base s
  have geo := sign_standard_geometry base s h.room h.upper
  have align := sign_standard_alignment base s h.stackAlign h.upper
  have separate : ∀ p, (scope (signStandardTarget base) actual).shared p →
      ¬(scope (signStandardTarget base) actual).exclusive p := by
    intro p shared exclusive
    change (outputRegion actual).Contains p ∨ (stackRegion actual).Contains p at exclusive
    change (∃ i, (imageRegion (signStandardTarget base) i).Contains p) ∨
      (constantsRegion (signStandardTarget base)).Contains p ∨ (childConstantsRegion (signStandardTarget base)).Contains p ∨
      ((inputRegion actual).Contains p ∧ ¬(outputRegion actual).Contains p) at shared
    rcases exclusive with out | stk
    · rcases shared with img | c | cc | ⟨_, notOut⟩
      · exact h.sharedApart p (.inl img) (geo.2.2.2.2.2.2.2.2.2 p out)
      · exact h.sharedApart p (.inr (.inl c)) (geo.2.2.2.2.2.2.2.2.2 p out)
      · exact h.sharedApart p (.inr (.inr cc)) (geo.2.2.2.2.2.2.2.2.2 p out)
      · exact notOut out
    · rcases shared with img | c | cc | ⟨input, _⟩
      · exact h.sharedApart p (.inl img) (geo.2.2.2.2.2.2.2.1 p stk)
      · exact h.sharedApart p (.inr (.inl c)) (geo.2.2.2.2.2.2.2.1 p stk)
      · exact h.sharedApart p (.inr (.inr cc)) (geo.2.2.2.2.2.2.2.1 p stk)
      · exact geo.2.2.2.2.1 p ⟨stk, input⟩
  refine {
    pc := regs.1
    images := ?_
    imageValid := h.imageValid
    executable := ?_
    imageAlign := h.imageAlign
    stackAlign := align.1
    returnAlign := ?_
    outputAlign := align.2.2
    inputAlign := align.2.1
    constantsAlign := h.constantsAlign
    childConstantsAlign := h.childConstantsAlign
    stackRoom := ?_
    stackValid := geo.1
    inputValid := geo.2.1
    outputValid := geo.2.2.1
    constantsValid := h.constantsValid
    childConstantsValid := h.childConstantsValid
    stackInput := geo.2.2.2.2.1
    stackOutput := geo.2.2.2.2.2.1
    outputInput := geo.2.2.2.1
    scopeSeparated := separate
    readChildConstants := ?_
    readInput := ?_
    readConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    inputCanonical := ?_
    constants := ?_
    inverse := ?_
    childConstants := ?_
    childInverse := ?_ }
  · intro i; simpa only [Crypto.Poly1305.RISCV64.loaded, regs.2.2.2.2.2] using h.image i
  · intro i; simpa only [regs.2.2.2.2.2] using h.executable i
  · simpa only [regs.2.1] using h.returnAlign
  · simpa only [regs.2.2.1] using h.room
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.readChildConstants p hit
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.workingRead p (geo.2.2.2.2.2.2.2.2.1 p hit)
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.readConstants p hit
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.workingRead p (geo.2.2.2.2.2.2.2.1 p hit)
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.workingWrite p (geo.2.2.2.2.2.2.2.1 p hit)
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.workingWrite p (geo.2.2.2.2.2.2.2.2.2 p hit)
  · simpa only [inputRegion, regs.2.2.2.1, regs.2.2.2.2.2] using h.inputCanonical
  · simpa only [regs.2.2.2.2.2] using h.constants
  · simpa only [regs.2.2.2.2.2] using h.inverse
  · simpa only [regs.2.2.2.2.2] using h.childConstants
  · simpa only [regs.2.2.2.2.2] using h.childInverse

end Crypto.BlsG1Uncompress.RISCV64
