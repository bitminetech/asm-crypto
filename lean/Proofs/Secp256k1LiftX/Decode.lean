import Proofs.Secp256k1LiftX.Sqrt

namespace Crypto.Secp256k1.LiftX

open EthLib.Cryptography
open EthLib.Cryptography.Secp256k1 (Fp Fn Point sec1)
open EthLib.Base.ByteOrder (ofBE)

set_option maxHeartbeats 1700000
set_option maxRecDepth 19000

def rhs (x : Fp) : Fp := x * x * x + 7
def candidateY (x : Fp) : Fp := (rhs x).pow exponent

def chooseRoot (y : Fp) (odd : Bool) : Fp :=
  if decide (y.val % 2 = 1) = odd then y else -y

def recover (x : Fp) (odd : Bool) : Option Point :=
  let y := candidateY x
  if y * y = rhs x then some (.affine x (chooseRoot y odd)) else none

private theorem rhs_eq (x : Fp) : ShortWeierstrass.Point.rhs x = rhs x := by
  unfold ShortWeierstrass.Point.rhs
  rw [if_pos (show (ShortWeierstrass.Params.a : Fp) = 0 from rfl)]
  rfl

theorem square_valid {x y : Fp} (h : y * y = rhs x) :
    (Point.affine x y).isOnCurve = true := by
  change (y * y == ShortWeierstrass.Point.rhs x) = true
  rw [rhs_eq,h,beq_self_eq_true]

theorem neg_valid {x y : Fp} (h : (Point.affine x y).isOnCurve = true) :
    (Point.affine x (-y)).isOnCurve = true := by
  rw [Point.isOnCurve_affine,map_neg,neg_mul_neg]
  exact (Point.isOnCurve_affine x y).mp h

def validate (p : Except Sec1.Sec1Error Point) : Option Point :=
  ((p >>= Sec1.validatePublicKey Fn.modulus 1).mapError Secp256k1.Secp256k1Error.ofSec1).toOption

theorem valid {x y : Fp} (h : (Point.affine x y).isOnCurve = true) :
    validate (.ok (.affine x y)) = some (.affine x y) := by
  simp only [validate,bind,Except.bind,Sec1.validatePublicKey,reduceCtorEq,↓reduceIte,
    h,Bool.not_true,Bool.false_eq_true,ne_eq,not_true_eq_false,false_and]
  rfl

private theorem root_eq (x : Fp) :
    sec1.sqrt? (ShortWeierstrass.Point.rhs x) =
      if candidateY x * candidateY x = rhs x then some (candidateY x) else none := by
  rw [rhs_eq]
  exact root _

def fromRoot (x : Fp) (odd : Bool) (opt : Option Fp) : Option Point :=
  validate (match opt with
    | none => .error .noSquareRoot
    | some y =>
      if decide (y.val % 2 = 1) = odd then .ok (.affine x y)
      else if y = 0 then .error .noRootOfParity
      else .ok (.affine x (-y)))

private theorem recover_start (params : Sec1.Params Fp.modulus) (x : Fp) (odd : Bool) :
    validate (Sec1.decompress params x odd) =
      fromRoot x odd (params.sqrt? (ShortWeierstrass.Point.rhs x)) := by
  unfold Sec1.decompress fromRoot
  generalize params.sqrt? (ShortWeierstrass.Point.rhs x) = c
  cases c <;> rfl

private theorem recover_aux (x y : Fp) (odd : Bool) :
    fromRoot x odd (if y * y = rhs x then some y else none) =
      if y * y = rhs x then some (.affine x (chooseRoot y odd)) else none := by
  unfold fromRoot
  by_cases h : y * y = rhs x
  · have curve := square_valid h
    have nz : y ≠ 0 := by
      intro hz
      apply PublicKey.y_ne curve
      rw [hz,map_zero]
    rw [if_pos h,if_pos h]
    simp only [nz,chooseRoot,↓reduceIte]
    split
    · exact valid curve
    · exact valid (neg_valid curve)
  · rw [if_neg h,if_neg h]; rfl

theorem recover_eq (x : Fp) (odd : Bool) :
    validate (Sec1.decompress sec1 x odd) = recover x odd :=
  (recover_start sec1 x odd).trans ((congrArg (fromRoot x odd) (root_eq x)).trans
    (recover_aux x (candidateY x) odd))

def publicBytes (v : Vector UInt8 33) : ByteArray := ⟨v.toArray⟩
def xValue (v : Vector UInt8 33) := ofBE (v.toList.drop 1)
def parsed (v : Vector UInt8 33) :=
  if h : xValue v < Fp.modulus then
    if v[0] = 2 then recover ⟨_,h⟩ false
    else if v[0] = 3 then recover ⟨_,h⟩ true
    else none
  else none

private theorem sizes (v : Vector UInt8 33) : (publicBytes v).size = 33 := v.size_toArray

private theorem extract_x (v : Vector UInt8 33) :
    ((publicBytes v).extract 1 33).data.toList = v.toList.drop 1 := by
  simp [Vector.toList, publicBytes, ByteArray.data_extract, Array.toList_extract,
    List.take_of_length_le]

private theorem read_field (slice : ByteArray) (len : slice.size = 32) :
    Sec1.readField sec1 slice =
      if h : ofBE slice.data.toList < Fp.modulus then
        .ok (⟨_, h⟩ : Fp)
      else .error (.coordinateTooLarge (ofBE slice.data.toList)) := by
  unfold Sec1.readField Sec1.fieldOfBytes?
  rw [if_pos (show slice.size = sec1.mlen from len)]
  by_cases h : ofBE slice.data.toList < Fp.modulus <;> simp only [h, ↓reduceDIte]

private theorem parameters : sec1.mlen = 32 := rfl


theorem peer_eq (v : Vector UInt8 33) : peer v = parsed v := by
  have width := sizes v
  have sx : ((publicBytes v).extract 1 33).size = 32 := by rw [ByteArray.size_extract, width]; decide
  have tag : (publicBytes v)[0]'(by omega) = v[0] := rfl
  change validate (Sec1.decode sec1 (publicBytes v)) = _
  unfold Sec1.decode
  simp only [parameters,width,show 32 + 1 = 33 by rfl,show 33 ≠ 1 by decide,↓reduceDIte]
  rw [tag,read_field _ sx,extract_x]
  unfold parsed xValue
  by_cases h : ofBE (v.toList.drop 1) < Fp.modulus
  · simp only [h,↓reduceDIte,bind,Except.bind]
    split
    · exact recover_eq _ _
    · split
      · exact recover_eq _ _
      · rfl
  · simp only [h,↓reduceDIte]; rfl

end Crypto.Secp256k1.LiftX
