import Proofs.BlsFastAggregateVerifyCached.Root
import Proofs.BlsG1Compress.Encoding
import EthLib.Base.Proofs.ByteOrder

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsG1Compress (fieldBytes flags encode encode_agrees)
open Crypto.BlsG1Uncompress (spec_encoding_eq parsedSpec specEncoding finiteSpec parseThen)
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Cryptography (Montgomery)
open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (toBE getElem_toBE)
open scoped EthLib.Cryptography.Bls.Fp

theorem field_roundtrip (x : Fp) : Fp.fromBytesBE (packBytes (fieldBytes x)) = .ok x := by
  change Fp.fromBytesBE x.toBytesBE = .ok x
  rw [Fp.fromBytesBE,if_neg (not_not.mpr (Fp.size_toBytesBE x)),Fp.toBytesBE,
    Montgomery.ofBytesBE_toBytesBE]

set_option exponentiation.threshold 512 in
theorem small_head (x : Fp) : (fieldBytes x)[0].toNat < 32 := by
  have eq : fieldBytes x = toBE 48 x.val := by
    apply Vector.toList_inj.mp
    rw [Fp.val]
    exact Montgomery.toBytesBE_eq x
  rw [eq,getElem_toBE,UInt8.toNat_ofNat']
  have bound := (Fp.val_lt x).trans (by decide +kernel : Fp.modulus < 32 * 256 ^ 47)
  have sm : x.val / 256 ^ 47 < 32 := (Nat.div_lt_iff_lt_mul (by decide)).mpr bound
  change x.val / 256 ^ 47 % 256 % 256 < 32
  omega

private theorem bits : ∀ (i : Fin 32) (s : Bool),
    let u := UInt8.ofNat i.val
    let h := u ||| flags false s
    h &&& 0x80 ≠ 0 ∧ h &&& 0x40 = 0 ∧ (h &&& 0x20 ≠ 0 ↔ s = true) ∧ h &&& 0x1f = u := by
  decide +kernel

theorem decode_finite (x y : Fp) (eq : y ^ 2 = x ^ 3 + 4) :
    G1.uncompress ((fieldBytes x).set 0 ((fieldBytes x)[0] ||| flags false y.signBit)) =
      .ok ⟨x,y,Fp.one⟩ := by
  have m := bits ⟨_,small_head x⟩ y.signBit
  simp only [UInt8.ofNat_toNat] at m
  obtain ⟨c,i,s,b⟩ := m
  rw [spec_encoding_eq]
  simp only [specEncoding,parsedSpec,Vector.getElem_set_self,c,i,s,b,ne_eq,not_true_eq_false,
    not_false_eq_true,decide_true,Bool.not_true,Bool.false_eq_true,if_false,Vector.set_set,Vector.set_getElem_self]
  rw [field_roundtrip,finiteSpec,parseThen,square_root x y eq]

theorem decode_sum (p : G1 Fp) (finite : p.isInfinity = false)
    (eq : p.toAffine.2 ^ 2 = p.toAffine.1 ^ 3 + 4) :
    G1.uncompress (G1.compress p) = .ok ⟨p.toAffine.1,p.toAffine.2,Fp.one⟩ := by
  rw [← encode_agrees,encode]
  simp only [finite]
  exact decode_finite _ _ eq

#print axioms field_roundtrip
#print axioms small_head
#print axioms decode_finite
#print axioms decode_sum

end Crypto.BlsFastAggregateVerifyCached
