import Reference.Secp256k1Sign

namespace Crypto.Secp256k1.Sign
open EthLib.Cryptography.Secp256k1
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject MAX_NONCES)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- The frame retains x before reduction. This distinguishes a terminal
    recovery error from rejection even when a later draw would succeed. -/
abbrev Pick := Fp × Fn

def project (entry : Fn × Fn × Fp × Fp) : Pick := (entry.2.2.1, entry.2.1)

def operand (t : Nat) : Fn :=
  if h : 0 < t ∧ t < Fn.modulus then ⟨t,h.2⟩ else 1

theorem operand_bounds (t : Nat) : 0 < (operand t).val ∧ (operand t).val < Fn.modulus := by
  refine ⟨?_,(operand t).isLt⟩
  unfold operand
  split
  · exact ‹0 < t ∧ t < Fn.modulus›.1
  · decide +kernel

def candidate (d e : Fn) (t : Nat) : Option Pick :=
  let k := operand t
  let x : Fp := match Point.mul k Point.generator with
    | .infinity => 0
    | .affine x _ => x
  let r : Fn := Fin.ofNat _ x.val
  let s := k.inv * (e + r * d)
  if 0 < t ∧ t < Fn.modulus then
    if r = 0 ∨ s = 0 then none else some (x, s)
  else none

def scan (d e : Fn) : Nat → NonceState → Option Pick → Option Pick
  | 0, _, saved => saved
  | n+1, state, saved =>
    let (t, next) := nonceNext state
    scan d e n (nonceReject next) (saved.or (candidate d e t))

theorem step (d e : Fn) (n : Nat) (state : NonceState) :
    (Ecdsa.domain.signWith d e (n+1) state).map project =
      (candidate d e (nonceNext state).1).or
        ((Ecdsa.domain.signWith d e n (nonceReject (nonceNext state).2)).map project) := by
  rw [EthLib.Cryptography.Ecdsa.Curve.signWith]
  cases draw : nonceNext state with
  | mk t next =>
    dsimp only
    unfold candidate operand
    by_cases h : 0 < t ∧ t < Fn.modulus
    · simp only [dif_pos h,if_pos h,Ecdsa.domain]
      cases pt : Point.mul (⟨t,h.2⟩ : Fn) Point.generator with
      | infinity =>
        have z : (Fin.ofNat Fn.modulus (0 : Fp).val : Fn) = 0 := rfl
        simp only [z,true_or,if_true,Option.or]
      | affine x y =>
        dsimp only
        split <;> rfl
    · simp only [dif_neg h,if_neg h,Option.or]

theorem scan_exact (d e : Fn) (n : Nat) (state : NonceState) (saved : Option Pick) :
    scan d e n state saved = saved.or ((Ecdsa.domain.signWith d e n state).map project) := by
  induction n generalizing state saved with
  | zero => cases saved <;> rfl
  | succ n ih =>
    rw [scan,step]
    dsimp only
    rw [ih]
    cases saved <;> rfl

def finish : Option Pick → Result
  | none => .noNonce
  | some (x,s) =>
    if Fn.modulus ≤ x.val then .unrecoverable
    else .signature (Fin.ofNat _ x.val) (if Ecdsa.isLowS s.val then s else -s)

def fixed (key hash : Vector UInt8 32) : Result :=
  let x := EthLib.Base.ByteOrder.ofBE key.toList
  if h : x < Fn.modulus then
    let d : Fn := ⟨x,h⟩
    if d = 0 then .invalidKey
    else finish (scan d (Fin.ofNat _ (Ecdsa.hashToInt hash)) MAX_NONCES (Ecdsa.nonceSeed d hash) none)
  else .invalidKey

theorem reduced (d e : Fn) (n : Nat) (state : NonceState) :
    ∀ out, Ecdsa.domain.signWith d e n state = some out →
      out.1 = Fin.ofNat Fn.modulus out.2.2.1.val := by
  induction n generalizing state with
  | zero => simp [EthLib.Cryptography.Ecdsa.Curve.signWith]
  | succ n ih =>
    intro out h
    rw [EthLib.Cryptography.Ecdsa.Curve.signWith] at h
    cases draw : nonceNext state with
    | mk t next =>
      rw [draw] at h
      dsimp only at h
      split at h
      · split at h
        · exact ih _ out h
        · split at h
          · exact ih _ out h
          · cases h
            rfl
      · exact ih _ out h

def normalize : Raw → Result
  | .error err => encode (.error err)
  | .ok (r,s,_) => .signature r (if Ecdsa.isLowS s.val then s else -s)

theorem finish_eq (d e : Fn) (n : Nat) (state : NonceState) :
    finish (scan d e n state none) = normalize (Ecdsa.signWith d e n state) := by
  rw [scan_exact, Ecdsa.signWith]
  cases eq : Ecdsa.domain.signWith d e n state with
  | none => rfl
  | some out =>
    obtain ⟨r,s,x,y⟩ := out
    have hr : r = Fin.ofNat Fn.modulus x.val := reduced _ _ _ _ _ eq
    subst r
    dsimp only [Option.or, Option.map, project, finish]
    split <;> rfl

theorem fixed_eq_reference (key hash : Vector UInt8 32) :
    fixed key hash = reference key hash := by
  unfold fixed reference
  dsimp only
  split
  · rename_i hx
    let d : Fn := ⟨EthLib.Base.ByteOrder.ofBE key.toList,hx⟩
    let e : Fn := Fin.ofNat _ (Ecdsa.hashToInt hash)
    unfold Ecdsa.sign
    split
    · rfl
    · rw [finish_eq]
      generalize Ecdsa.signWith _ _ _ _ = raw
      cases raw with
      | error err => rfl
      | ok triple =>
        obtain ⟨r,s,odd⟩ := triple
        simp only [normalize,bind,Except.bind]
        split <;> rfl
  · rfl

def lengths : Nat → List Nat
  | 0 => []
  | n+1 => 32 :: 33 :: 32 :: lengths n

theorem budget : MAX_NONCES = 16 ∧ ([97,32,97,32] ++ lengths MAX_NONCES).length = 52 :=
  by decide +kernel

end Crypto.Secp256k1.Sign
