import Proofs.Ed25519PointDecode.Reference
import Reference.Ed25519AddRFC
import Reference.Ed25519SubRFC
import Reference.Ed25519FePow
import Reference.Ed25519FreezeRFC

namespace Crypto.Ed25519.PointDecode

open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open PointEncode (Encoding prime)
open PointDouble (F)

def field (bytes : Encoding) : F := (ofLE bytes : F)

def add := Crypto.Ed25519.Add.reference
def sub := Crypto.Ed25519.Sub.reference
def mul := Crypto.Ed25519.FeMul.reference
def freeze := Crypto.Ed25519.Freeze.rfcFreeze
def exponentBytes : Encoding := toLE 32 exponent
def power (a : Encoding) : Encoding := Crypto.Ed25519.FePow.foldedReference a exponentBytes

theorem ofLE_bytes (n : Nat) (h : n < 256 ^ 32) : ofLE (toLE 32 n) = n := by
  rw [ofLE_toLE, Nat.mod_eq_of_lt h]

theorem field_bytes (n : Nat) (h : n < 256 ^ 32) : field (toLE 32 n) = (n : F) := by
  rw [field, ofLE_bytes n h]

theorem field_mul (a b : Encoding) : field (mul a b) = field a * field b := by
  change (ofLE (mul a b) : F) = _
  rw [← ZMod.natCast_mod (ofLE (mul a b)) prime]
  change ((ofLE (mul a b) % Crypto.Ed25519.FeMul.rfcPrime : Nat) : F) = _
  unfold mul
  rw [Crypto.Ed25519.FeMul.reference_rfc, Crypto.Ed25519.FeMul.rfcProduct]
  change (reduce (ofLE a * ofLE b) : F) = _
  rw [cast_reduce, Nat.cast_mul]
  rfl

theorem field_add (a b : Encoding) : field (add a b) = field a + field b := by
  change (ofLE (add a b) : F) = _
  rw [← ZMod.natCast_mod (ofLE (add a b)) prime]
  change ((ofLE (add a b) % Crypto.Ed25519.Add.rfcPrime : Nat) : F) = _
  unfold add
  rw [Crypto.Ed25519.Add.reference_rfc, Crypto.Ed25519.Add.rfcSum]
  change (reduce (ofLE a + ofLE b) : F) = _
  rw [cast_reduce, Nat.cast_add]
  rfl

theorem field_sub (a b : Encoding) : field (sub a b) = field a - field b := by
  change (ofLE (sub a b) : F) = _
  rw [← ZMod.natCast_mod (ofLE (sub a b)) prime]
  change ((ofLE (sub a b) % Crypto.Ed25519.Sub.rfcPrime : Nat) : F) = _
  unfold sub
  rw [Crypto.Ed25519.Sub.reference_rfc, Crypto.Ed25519.Sub.rfcDifference]
  change (reduce (ofLE a + prime - reduce (ofLE b)) : F) = _
  have hb := reduce_lt (ofLE b)
  rw [cast_reduce, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    add_zero, cast_reduce]
  rfl

theorem field_power (a : Encoding) : field (power a) = field a ^ exponent := by
  have ee : ofLE exponentBytes = exponent := ofLE_bytes _ (by decide +kernel)
  have he : ofLE exponentBytes < 2 ^ 255 := by rw [ee]; decide +kernel
  have hf := Crypto.Ed25519.FePow.foldedReference_rfc a exponentBytes he
  change ofLE (power a) % prime = reduce (ofLE a ^ ofLE exponentBytes) at hf
  unfold field
  rw [← ZMod.natCast_mod (ofLE (power a)) prime, hf, cast_reduce, ee, Nat.cast_pow]

theorem freeze_value (a : Encoding) : ofLE (freeze a) = (field a).val := by
  rw [freeze, Crypto.Ed25519.Freeze.rfcFreeze_value, field, ZMod.val_natCast]
  rfl

structure CandidateCalls where
  u : Encoding
  v : Encoding
  root : Encoding

/-- Byte-level field calls in the decoder before testing its square-root candidate. -/
def candidateCalls (ordinate : Encoding) : CandidateCalls :=
  let y2 := mul ordinate ordinate
  let one := toLE 32 1
  let u := sub y2 one
  let v := add (mul y2 (toLE 32 coefficient)) one
  let v2 := mul v v
  let v3 := mul v2 v
  let v6 := mul v3 v3
  let v7 := mul v6 v
  let root := mul (mul u v3) (power (mul u v7))
  ⟨u, v, root⟩

theorem candidateCalls_value (ordinate : Encoding) :
    let c := candidateCalls ordinate
    field c.u = field ordinate ^ 2 - 1 ∧
    field c.v = (coefficient : F) * field ordinate ^ 2 + 1 ∧
    field c.root =
      field c.u * field c.v ^ 3 * (field c.u * field c.v ^ 7) ^ exponent := by
  dsimp only [candidateCalls]
  simp only [field_mul, field_add, field_sub, field_power,
    field_bytes coefficient (by decide +kernel), field_bytes 1 (by decide +kernel), Nat.cast_one]
  constructor
  · ring
  constructor
  · ring
  · ring

def zero : Encoding := toLE 32 0
def one : Encoding := toLE 32 1

def checkRoot (c : CandidateCalls) : Option Encoding :=
  let w := freeze (mul (mul c.root c.root) c.v)
  let u := freeze c.u
  let negativeU := freeze (sub zero u)
  if ofLE w = ofLE u then some (freeze c.root)
  else if ofLE w = ofLE negativeU then some (freeze (mul c.root (toLE 32 sqrtMinusOne)))
  else none

theorem field_zero : field zero = 0 := by
  unfold zero
  rw [field_bytes 0 (by decide +kernel), Nat.cast_zero]

theorem field_freeze (bytes : Encoding) : field (freeze bytes) = field bytes := by
  unfold field
  rw [freeze_value, ZMod.natCast_zmod_val]
  rfl

theorem value_eq {a : Encoding} {n : Nat} (h : field a = (n : F)) (hn : n < prime) :
    ofLE (freeze a) = n := by
  rw [freeze_value, h, val_cast hn]

theorem checkRoot_value {c : CandidateCalls} {u v : Nat} (hu : u < prime)
    (eu : field c.u = (u : F)) (ev : field c.v = (v : F))
    (ex : field c.root = (candidate u v : F)) :
    (checkRoot c).map ofLE = unsignedRoot u v := by
  have wu : ofLE (freeze (mul (mul c.root c.root) c.v)) =
      reduce (v * candidate u v ^ 2) := by
    apply value_eq _ (reduce_lt _)
    rw [cast_reduce, Nat.cast_mul, Nat.cast_pow, field_mul, field_mul, ex, ev]
    ring
  have pu := value_eq eu hu
  have nu : ofLE (freeze (sub zero (freeze c.u))) = neg u := by
    apply value_eq _ (reduce_lt _)
    rw [field_sub, field_zero, zero_sub, field_freeze, eu]
    exact (cast_neg hu).symm
  have cx : ofLE (freeze c.root) = candidate u v := value_eq ex (reduce_lt _)
  have sx : ofLE (freeze (mul c.root (toLE 32 sqrtMinusOne))) =
      reduce (candidate u v * sqrtMinusOne) := by
    apply value_eq _ (reduce_lt _)
    have hb : sqrtMinusOne < 256 ^ 32 := by rw [sqrtMinusOneValue]; decide +kernel
    rw [field_mul, ex, field_bytes sqrtMinusOne hb, cast_reduce, Nat.cast_mul]
  dsimp only [checkRoot, unsignedRoot]
  rw [wu, pu, nu]
  split <;> first | simp only [Option.map_some, cx] | skip
  split <;> simp only [Option.map_some, sx, Option.map_none]

def signCalls (bit : Nat) (root : Encoding) : Option Encoding :=
  if ofLE root = 0 ∧ bit = 1 then none
  else if ofLE root % 2 = bit then some root
  else some (freeze (sub zero root))

theorem signCalls_value {bit : Nat} {root : Encoding} (hr : ofLE root < prime) :
    (signCalls bit root).map ofLE = selectSign bit (ofLE root) := by
  have negValue : ofLE (freeze (sub zero root)) = neg (ofLE root) := by
    apply value_eq _ (reduce_lt _)
    rw [field_sub, field_zero, zero_sub]
    exact (cast_neg hr).symm
  unfold signCalls selectSign
  split
  · rfl
  · split
    · rfl
    · exact congrArg some negValue

def decodeCalls (enc : Encoding) : Option (Encoding × Encoding × Encoding × Encoding) := do
  if y enc ≥ prime then none else
    let ordinate := toLE 32 (y enc)
    let root ← checkRoot (candidateCalls ordinate)
    let x ← signCalls (sign enc) root
    pure (x, ordinate, one, mul x ordinate)

theorem decodeCalls_value (enc : Encoding) :
    (decodeCalls enc).map (fun p => (ofLE p.1, ofLE p.2.1)) = reference enc := by
  dsimp only [decodeCalls, reference]
  split
  · rfl
  · rename_i hy
    have yy := Nat.lt_of_not_ge hy
    have yyBytes : y enc < 256 ^ 32 := yy.trans (by decide +kernel)
    let u := reduce (y enc ^ 2 + prime - 1)
    let v := reduce (coefficient * y enc ^ 2 + 1)
    let c := candidateCalls (toLE 32 (y enc))
    obtain ⟨cu, cv, cx⟩ := candidateCalls_value (toLE 32 (y enc))
    rw [field_bytes _ yyBytes] at cu cv
    have eu : field c.u = (u : F) := cu.trans (cast_u _).symm
    have ev : field c.v = (v : F) := cv.trans (cast_v _).symm
    have ex : field c.root = (candidate u v : F) := by
      change field c.root = field c.u * field c.v ^ 3 * (field c.u * field c.v ^ 7) ^ exponent at cx
      rw [cx, eu, ev, cast_candidate]
    have check := checkRoot_value (reduce_lt _) eu ev ex
    change (checkRoot c).map ofLE = unsignedRoot u v at check
    change Option.map _ ((checkRoot c).bind _) = (unsignedRoot u v).bind _
    rw [← check]
    cases hc : checkRoot c with
    | none => rfl
    | some root =>
      have hs := unsignedRoot_sound (reduce_lt _) (check.symm.trans (by rw [hc]; rfl))
      have select := signCalls_value (bit := sign enc) hs.1
      change Option.map _ ((signCalls (sign enc) root).bind _) =
        (selectSign (sign enc) (ofLE root)).bind _
      rw [← select]
      cases hh : signCalls (sign enc) root with
      | none => rfl
      | some selected =>
        change some (ofLE selected, ofLE (toLE 32 (y enc))) = some (ofLE selected, y enc)
        rw [ofLE_bytes _ yyBytes]

theorem decodeCalls_coordinates {enc x y z t}
    (h : decodeCalls enc = some (x, y, z, t)) :
    CanonicalPoint enc (ofLE x) (ofLE y) ∧ ofLE z = 1 ∧
      reduce (ofLE t) = reduce (ofLE x * ofLE y) := by
  have decoded := decodeCalls_value enc
  rw [h, Option.map_some] at decoded
  refine ⟨reference_sound decoded.symm, ?_⟩
  dsimp only [decodeCalls] at h
  split at h
  · cases h
  · cases hr : checkRoot (candidateCalls (toLE 32 (PointDecode.y enc))) with
    | none =>
      rw [hr] at h
      cases h
    | some root =>
      rw [hr] at h
      change ((signCalls (sign enc) root).bind fun a =>
        some (a, toLE 32 (PointDecode.y enc), one, mul a (toLE 32 (PointDecode.y enc)))) =
        some (x, y, z, t) at h
      cases hs : signCalls (sign enc) root with
      | none =>
        rw [hs] at h
        cases h
      | some selected =>
        rw [hs] at h
        change some (selected, toLE 32 (PointDecode.y enc), one,
          mul selected (toLE 32 (PointDecode.y enc))) = some (x, y, z, t) at h
        have h' := Option.some.inj h
        have hz := congrArg (fun p : Encoding × Encoding × Encoding × Encoding => p.2.2.1) h'
        have ht := congrArg (fun p : Encoding × Encoding × Encoding × Encoding => p.2.2.2) h'
        have hy := congrArg (fun p : Encoding × Encoding × Encoding × Encoding => p.2.1) h'
        have hx := congrArg (fun p : Encoding × Encoding × Encoding × Encoding => p.1) h'
        change one = z at hz
        change mul selected (toLE 32 (PointDecode.y enc)) = t at ht
        change toLE 32 (PointDecode.y enc) = y at hy
        change selected = x at hx
        rw [← hz, ← ht, ← hy, ← hx]
        exact ⟨ofLE_bytes 1 (by decide +kernel), Crypto.Ed25519.FeMul.reference_rfc _ _⟩

theorem decodeCalls_rejects (enc : Encoding) :
    decodeCalls enc = none ↔ ¬ ∃ x ordinate, CanonicalPoint enc x ordinate := by
  constructor
  · intro hn
    rintro ⟨x, ordinate, hcanon⟩
    have decoded := decodeCalls_value enc
    rw [hn, reference_complete hcanon] at decoded
    cases decoded
  · intro hn
    cases h : decodeCalls enc with
    | none => rfl
    | some value =>
      obtain ⟨x, ordinate, z, t⟩ := value
      exact False.elim (hn ⟨ofLE x, ofLE ordinate, (decodeCalls_coordinates h).1⟩)

end Crypto.Ed25519.PointDecode
