import Proofs.KzgBatchInverse.RISCVConstants
import Proofs.KzgProofImpl.Frozen
import Proofs.KzgProofImpl.RISCVComposite

namespace Crypto.Kzg.ProofImpl.RISCV64.Inversion
open Crypto.Kzg.BatchInverse (Stack exec_of_perm)
open Crypto.Kzg.BatchInverse.RISCV64.Inversion
open Crypto.Kzg.FrPow.RISCV64
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Baseline
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants)


set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

open Crypto.Kzg.FrInverse (inverseExponent)
open Crypto.Kzg.FrPow (ExponentWords)

structure Separate (r : Request) (base : Address) : Prop where
  one : Frozen r (linkedOne (powerAt base))
  pool : Frozen r (modulusArea (powerAt base))
  exp : Frozen r (Crypto.Kzg.BatchInverse.RISCV64.Inversion.exponent base)
  mul : Frozen r (codeArea (powerAt base) .multiply)

variable {r : Request} {f : Stack} {base entry : Address} {s t : CPU} {es : List (List Crypto.RISCV64.Access)}

theorem preserveRead (path : Crypto.RISCV64.Linked.Replay (images entry) s es t)
    (p : Address) (can : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
    path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using can)

theorem advance (c : Constants f base s) (d : Separate r base)
    (perm : ∀ p, t.mem.perm p = s.mem.perm p)
    (read : ∀ p, s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)
    (loaded : Crypto.RISCV64.Linked.Loaded (images entry) t.mem) (addr : base = BatchInverse.RISCV64.receiver (batch entry) .invert)
    (fixed : Unchanged r f s.mem t.mem) : Constants f base t := by
  have one : readLimbs t.mem (linkedOne (powerAt base)).base = readLimbs s.mem (linkedOne (powerAt base)).base :=
    fixed.limbs c.oneExtent c.oneAway d.one (Nat.le_refl _)
  have exp : readLimbs t.mem (Crypto.Kzg.BatchInverse.RISCV64.Inversion.exponent base).base = readLimbs s.mem (Crypto.Kzg.BatchInverse.RISCV64.Inversion.exponent base).base :=
    fixed.limbs c.exponentExtent c.expAway d.exp (Nat.le_refl _)
  have pool : readLimbs t.mem (modulusArea (powerAt base)).base = readLimbs s.mem (modulusArea (powerAt base)).base :=
    fixed.limbs c.poolExtent c.poolAway d.pool (by change 32 ≤ 40;decide)
  have inv : t.mem.read64 ((modulusArea (powerAt base)).base + 32#64) = s.mem.read64 ((modulusArea (powerAt base)).base + 32#64) :=
    fixed.word c.poolExtent c.poolAway d.pool 32 (Nat.le_refl _)
  subst base
  exact {
    invCode := loaded.bytes (.child .inverse)
    invAlign := c.invAlign
    invExtent := c.invExtent
    invAway := c.invAway
    code := ⟨fun i => loaded.bytes (.child (.child i)),fun i => loaded.readOnly (.child (.child i))⟩
    codeValid := c.codeValid
    exec := fun i => (exec_of_perm perm _ _).trans (c.exec i)
    codeAlignment := c.codeAlignment
    exponentExtent := c.exponentExtent
    exponentAligned := c.exponentAligned
    exponentRead := fun p hp => read p (c.exponentRead p hp)
    oneExtent := c.oneExtent
    oneAligned := c.oneAligned
    oneRead := fun p hp => read p (c.oneRead p hp)
    oneMatch := one.trans c.oneMatch
    poolExtent := c.poolExtent
    poolAligned := c.poolAligned
    poolRead := fun p hp => read p (c.poolRead p hp)
    modulusMatch := pool.trans c.modulusMatch
    inverseMatch := inv.trans c.inverseMatch
    codeAway := c.codeAway
    poolAway := c.poolAway
    oneAway := c.oneAway
    expAway := c.expAway
    literal := by rw [exp];exact c.literal
  }

end Crypto.Kzg.ProofImpl.RISCV64.Inversion
