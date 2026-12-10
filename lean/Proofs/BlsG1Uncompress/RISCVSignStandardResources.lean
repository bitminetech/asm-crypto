import Proofs.BlsG1Uncompress.RISCVSignStandardPlacement
import Proofs.BlsG1Uncompress.RISCVExtendedFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSignBit.RISCV64.StandardCall

structure SignStandardResources (base : Addr) (s : CPU) where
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
  constantsReadonly : ∀ i < 56, let p := s.mem.perm ((constantsRegion (signStandardTarget base)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false
  childConstantsReadonly : ∀ i < 56, let p := s.mem.perm ((childConstantsRegion (signStandardTarget base)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false

theorem sign_standard_resources_after {base : Addr} {s t : CPU} {events : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (h : SignStandardResources base s) (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (bounded : (readLimbs t.mem (t.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus) :
    SignStandardPlacement base t := by
  have work : signStandardWorking t = signStandardWorking s := by simp only [signStandardWorking, stack]
  have constants := run.readonly_limbs (constantsRegion (signStandardTarget base)).base (fun i hi => h.constantsReadonly i (by omega))
  have childConstants := run.readonly_limbs (childConstantsRegion (signStandardTarget base)).base (fun i hi => h.childConstantsReadonly i (by omega))
  have inverse := run.readonly_word ((constantsRegion (signStandardTarget base)).base + 48#64) (fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.constantsReadonly (48 + i.val) (by have := i.isLt; omega))
  have childInverse := run.readonly_word ((childConstantsRegion (signStandardTarget base)).base + 48#64) (fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.childConstantsReadonly (48 + i.val) (by have := i.isLt; omega))
  refine {
    room := ?_
    upper := ?_
    stackAlign := ?_
    workingRead := ?_
    workingWrite := ?_
    returnAlign := h.returnAlign
    image := ?_
    imageValid := h.imageValid
    executable := ?_
    imageAlign := h.imageAlign
    constantsAlign := h.constantsAlign
    childConstantsAlign := h.childConstantsAlign
    constantsValid := h.constantsValid
    childConstantsValid := h.childConstantsValid
    sharedApart := ?_
    readConstants := ?_
    readChildConstants := ?_
    constants := ?_
    inverse := ?_
    childConstants := ?_
    childInverse := ?_
    inputCanonical := bounded }
  · simpa only [stack] using h.room
  · simpa only [stack] using h.upper
  · simpa only [stack] using h.stackAlign
  · intro p hit; exact run.keeps_read_byte p (h.workingRead p (work ▸ hit))
  · intro p hit; exact run.keeps_write p 1 (h.workingWrite p (work ▸ hit))
  · intro i; exact (run.keeps_executable_image (h.image i) (h.executable i)).1
  · intro i; exact run.keeps_exec _ _ (h.executable i)
  · intro p hit inside; exact h.sharedApart p hit (work ▸ inside)
  · intro p hit; exact run.keeps_read_byte p (h.readConstants p hit)
  · intro p hit; exact run.keeps_read_byte p (h.readChildConstants p hit)
  · rw [constants]; exact h.constants
  · rw [inverse]; exact h.inverse
  · rw [childConstants]; exact h.childConstants
  · rw [childInverse]; exact h.childInverse

end Crypto.BlsG1Uncompress.RISCV64
