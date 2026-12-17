import Proofs.KzgBatchInverse.X86Constants
import Proofs.KzgProofImpl.Frozen
import Proofs.KzgProofImpl.X86Composite

namespace Crypto.Kzg.ProofImpl.X86_64.Inversion
open Crypto.Kzg.BatchInverse (Stack exec_of_perm)
open Crypto.Kzg.BatchInverse.X86_64.Inversion
open Crypto.Kzg.FrPow.X86_64
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrMul.X86_64 (poolRegion correctionConstants constantWord)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)

open Crypto.X86_64 (byteView)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

open Crypto.Kzg.FrInverse (inverseExponent)
open Crypto.Kzg.FrPow (ExponentWords)

structure Separate (r : Request) (base : Address) : Prop where
  one : Frozen r (linkedOne (powerAt base))
  pool : Frozen r (poolRegion (multiplyAddress (powerAt base)))
  exp : Frozen r (Crypto.Kzg.BatchInverse.X86_64.Inversion.exponent base)

variable {r : Request} {f : Stack} {base entry : Address} {authority : Authority} {s t : Cpu} {es : List (Crypto.X86_64.Event)}

theorem preserveCode {bytes : List (Array UInt8)} {ptr : Address}
    (stable : ∀ p, ¬authority.writable p → t.mem.read p = s.mem.read p) (ro : ∀ p, authority.executable p → ¬authority.writable p)
    (exec : ∀ i < byteLength bytes, canonical (ptr + BitVec.ofNat 64 i) = true ∧
      authority.executable (ptr + BitVec.ofNat 64 i)) (code : loaded bytes ptr s) :
    loaded bytes ptr t := by
  intro i hi
  exact (congrArg UInt8.ofBitVec (stable _ (ro _ (exec i hi).2))).trans (code i hi)

private theorem pool_word (c : Constants f base authority s) (d : Separate r base)
    (fixed : Unchanged r f (byteView s.mem) (byteView t.mem)) (off : Nat) (fit : off+8 ≤ 40) :
    constantWord t (multiplyAddress (powerAt base)) off = constantWord s (multiplyAddress (powerAt base)) off := by
  unfold constantWord
  rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64,BitVec.ofNat_add,← BitVec.add_assoc]
  exact fixed.word c.poolExtent c.poolAway d.pool off fit

theorem advance (c : Constants f base authority s) (d : Separate r base)
    (stable : ∀ p, ¬authority.writable p → t.mem.read p = s.mem.read p)
    (ro : ∀ p, authority.executable p → ¬authority.writable p)
    (fixed : Unchanged r f (byteView s.mem) (byteView t.mem)) : Constants f base authority t := by
  have one : readLimbs t.mem (linkedOne (powerAt base)).base = readLimbs s.mem (linkedOne (powerAt base)).base :=
    fixed.limbs c.oneExtent c.oneAway d.one (Nat.le_refl _)
  have exp : readLimbs t.mem (Crypto.Kzg.BatchInverse.X86_64.Inversion.exponent base).base = readLimbs s.mem (Crypto.Kzg.BatchInverse.X86_64.Inversion.exponent base).base :=
    fixed.limbs c.expExtent c.expAway d.exp (Nat.le_refl _)
  have words : correctionConstants t (multiplyAddress (powerAt base)) =
      correctionConstants s (multiplyAddress (powerAt base)) := by
    unfold correctionConstants
    rw [pool_word c d fixed 0 (by decide),pool_word c d fixed 8 (by decide),
      pool_word c d fixed 16 (by decide),pool_word c d fixed 24 (by decide)]
  exact {
    invCode := preserveCode (s := s) (t := t) stable ro (bytes := Crypto.Kzg.FrInverse.Qualified.x86Prefix) c.invExec c.invCode
    invExec := c.invExec
    invExtent := c.invExtent
    invAway := c.invAway
    code := fun w => preserveCode (s := s) (t := t) stable ro (c.codeAccess w) (c.code w)
    codeExtent := c.codeExtent
    codeAccess := c.codeAccess
    product := preserveCode (s := s) (t := t) stable ro c.productAccess c.product
    productExtent := c.productExtent
    productAccess := c.productAccess
    oneExtent := c.oneExtent
    oneRead := c.oneRead
    oneMatch := one.trans c.oneMatch
    expExtent := c.expExtent
    expRead := c.expRead
    poolExtent := c.poolExtent
    poolRead := c.poolRead
    modulusMatches := by rw [words];exact c.modulusMatches
    inverseMatches := (pool_word c d fixed 32 (by decide)).trans c.inverseMatches
    codeAway := c.codeAway
    mulAway := c.mulAway
    poolAway := c.poolAway
    oneAway := c.oneAway
    expAway := c.expAway
    literal := by rw [exp];exact c.literal
  }

end Crypto.Kzg.ProofImpl.X86_64.Inversion
