import Proofs.Secp256k1Sign.Arithmetic

namespace Crypto.Secp256k1.Sign
open EthLib.Cryptography.Secp256k1 (Fn Fp)
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject MAX_NONCES)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
attribute [local irreducible] generatorX scalarCalls EthLib.Cryptography.Secp256k1.Point.mul

def selectWord {w : Nat} (take : Bool) (old fresh : BitVec w) : BitVec w :=
  let mask := 0#w - BitVec.ofNat w take.toNat
  old ^^^ ((old ^^^ fresh) &&& mask)

theorem selectWord_eq {w : Nat} (take : Bool) (old fresh : BitVec w) :
    selectWord take old fresh = if take then fresh else old := by
  cases take <;> simp [selectWord, BitVec.neg_one_eq_allOnes, ← BitVec.xor_assoc]

/-- The flag controls selection. The initial words may contain seed material. -/
structure Slots where
  full : Bool
  x : BitVec 256
  s : BitVec 256

def Slots.value (slots : Slots) : Option Pick :=
  if slots.full then some (Fin.ofNat _ slots.x.toNat, Fin.ofNat _ slots.s.toNat) else none

def Slots.merge (slots fresh : Slots) : Slots :=
  let take := fresh.full && !slots.full
  ⟨slots.full || take, selectWord take slots.x fresh.x, selectWord take slots.s fresh.s⟩

theorem Slots.merge_value (a b : Slots) :
    (a.merge b).value = a.value.or b.value := by
  cases a with
  | mk old x s =>
    cases b with
    | mk new u v =>
      cases old <;> cases new <;> simp [merge,value,selectWord_eq,Option.or]

def draw (d e : Fn) (t : Nat) : Slots :=
  let k := operand t
  let x := generatorX k
  let r := x % order
  let s := scalarCalls r d.val e.val k.val
  ⟨decide (0 < t ∧ t < order) && decide (r ≠ 0) && decide (s ≠ 0),
    BitVec.ofNat 256 x, BitVec.ofNat 256 s⟩

private theorem slot (t x s : Nat) (hx : x < 2^256) (hs : s < 2^256) :
    Slots.value ⟨decide (0 < t ∧ t < order) && decide (x % order ≠ 0) && decide (s ≠ 0),
      BitVec.ofNat 256 x, BitVec.ofNat 256 s⟩ =
      (if 0 < t ∧ t < order then
        if x % order = 0 ∨ s = 0 then none else some (Fin.ofNat _ x, Fin.ofNat _ s)
      else none) := by
  simp only [Slots.value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hs,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases ht : 0 < t ∧ t < order
  · rw [if_pos ht]
    by_cases hr : x % order = 0
    · rw [if_pos (Or.inl hr),if_neg (fun h => h.1.2 hr)]
    · by_cases hz : s = 0
      · rw [if_pos (Or.inr hz),if_neg (fun h => h.2 hz)]
      · rw [if_pos ⟨⟨ht,hr⟩,hz⟩,if_neg (fun h => h.elim hr hz)]
  · rw [if_neg ht,if_neg (fun h => ht h.1.1)]

theorem draw_value (d e : Fn) (t : Nat) : (draw d e t).value = computed d e t := by
  have hx : generatorX (operand t) < 2^256 := by
    rw [generatorX_eq _ (operand_bounds t).1]
    cases EthLib.Cryptography.Secp256k1.Point.mul (operand t)
        EthLib.Cryptography.Secp256k1.Point.generator with
    | infinity => decide +kernel
    | affine x y => exact Nat.lt_trans x.isLt (by decide +kernel)
  have hs (r : Nat) : scalarCalls r d.val e.val (operand t).val < 2^256 :=
    by
      apply Nat.lt_trans _ (by decide +kernel : order < 2^256)
      unfold scalarCalls
      exact product_lt _ _
  exact slot t _ _ hx (hs (generatorX (operand t) % order))

def loop (d e : Fn) : Nat → NonceState → Slots → Slots
  | 0, _, a => a
  | n+1, state, a =>
    let (t,next) := nonceNext state
    loop d e n (nonceReject next) (a.merge (draw d e t))

theorem loop_value (d e : Fn) (n : Nat) (st : NonceState) (a : Slots) :
    (loop d e n st a).value = execute d e n st a.value := by
  induction n generalizing st a with
  | zero => rfl
  | succ n ih =>
    rw [loop,execute]
    dsimp only
    rw [ih,Slots.merge_value,draw_value]

def calls (key hash : Vector UInt8 32) (x s : BitVec 256) : Result :=
  let scalar := EthLib.Base.ByteOrder.ofBE key.toList
  if h : scalar < order then
    let d : Fn := ⟨scalar,h⟩
    if d = 0 then .invalidKey
    else
      let e : Fn := Fin.ofNat _ (EthLib.Cryptography.Secp256k1.Ecdsa.hashToInt hash)
      let state := EthLib.Cryptography.Secp256k1.Ecdsa.nonceSeed d hash
      finish (loop d e MAX_NONCES state ⟨false,x,s⟩).value
  else .invalidKey

theorem calls_eq_reference (key hash : Vector UInt8 32) (x s : BitVec 256) :
    calls key hash x s = reference key hash := by
  rw [← fixed_eq_reference]
  have empty : (Slots.mk false x s).value = none := rfl
  simp only [calls,loop_value,execute_eq,empty,fixed,order]

theorem low_min (s : Fn) :
    min s.val (order - s.val) =
      (if EthLib.Cryptography.Secp256k1.Ecdsa.isLowS s.val then s else -s).val := by
  have lt : s.val < order := s.isLt
  unfold EthLib.Cryptography.Secp256k1.Ecdsa.isLowS
  by_cases h : s.val ≤ order / 2
  · rw [if_pos (decide_eq_true h),Nat.min_eq_left (by omega)]
  · rw [if_neg (by exact fun eq => h (of_decide_eq_true eq)), Nat.min_eq_right (by omega)]
    change order - s.val = (order - s.val) % order
    rw [Nat.mod_eq_of_lt (by omega)]

theorem no_nonce : finish none = .noNonce := rfl

theorem recovery_failure (x : Fp) (s : Fn) (h : order ≤ x.val) :
    finish (some (x,s)) = .unrecoverable := by rw [finish, if_pos h]

end Crypto.Secp256k1.Sign
