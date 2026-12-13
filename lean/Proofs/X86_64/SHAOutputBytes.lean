import Proofs.X86_64.SHAReturn

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256
open Crypto.ChaCha20

private theorem wordWriteOutside (m : Mem) (a p v : Val) (n : Nat)
    (unchanged : ∀ i, i < n → p ≠ a + BitVec.ofNat 64 i) :
    (m.writeN a v n).read p = m.read p := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    rw [Mem.writeN, ih, Mem.read_write_ne]
    · have atZero := unchanged 0 (by omega)
      exact fun eq => atZero (eq.trans (BitVec.add_zero a).symm)
    · intro i hi
      change p ≠ a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact unchanged _ (by omega)

private theorem wordWriteInside (m : Mem) (a v : Val) (n i : Nat) (hn : n ≤ 8) (hi : i < n) :
    (m.writeN a v n).read (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  induction n generalizing m a v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      change (m.writeN a v (n + 1)).read (a + 0#64) = v.extractLsb' 0 8
      rw [BitVec.add_zero, Mem.writeN, wordWriteOutside, Mem.read_write_same,
        BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64)]
      intro i hi eq
      change a = a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i at eq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
      have zero := congrArg (fun x : Val => x - a) eq
      dsimp only at zero
      rw [BitVec.sub_self, BitVec.add_comm a, BitVec.add_sub_cancel] at zero
      have nan := congrArg BitVec.toNat zero
      rw [BitVec.toNat_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at nan
      omega
    | succ i =>
      rw [Mem.writeN]
      rw [show a + BitVec.ofNat 64 (i + 1) = a + 1 + BitVec.ofNat 64 i by
        rw [Nat.add_comm i, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl]
      rw [ih _ _ _ _ (by omega) (by omega)]
      rw [← BitVec.setWidth_ushiftRight_eq_extractLsb,
        ← BitVec.setWidth_ushiftRight_eq_extractLsb, ← BitVec.shiftRight_add]
      rw [show 8 + 8 * i = 8 * (i + 1) by omega]

private theorem sameBase (a : Val) (i j : Nat) (hi : i < 32) (hj : j < 32) (neq : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro eq
  have bv := congrArg (fun x : Val => x - a) eq
  dsimp only at bv
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.add_comm a, BitVec.add_sub_cancel] at bv
  have nu := congrArg BitVec.toNat bv
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at nu
  exact neq nu

private theorem vectorWriteByte (m : Mem) (a : Val) (v : BitVec 128) (i : Nat) (hi : i < 16) :
    (writeVector m a v).read (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold writeVector Mem.writeSize
  change (((m.writeN a (v.setWidth 64) 8).writeN (a + 8) ((v >>> 64).setWidth 64) 8).read
    (a + BitVec.ofNat 64 i)) = _
  by_cases lo : i < 8
  · rw [wordWriteOutside, wordWriteInside _ _ _ _ _ (by decide) lo]
    · apply BitVec.eq_of_getLsbD_eq
      intro bit hb
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      simp [show 8 * i + bit < 64 by omega, hb]
    · intro j hj
      change a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 8 + BitVec.ofNat 64 j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact sameBase a _ _ (by omega) (by omega) (by omega)
  · rw [show a + BitVec.ofNat 64 i = a + 8 + BitVec.ofNat 64 (i - 8) by
      change a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]]
    rw [wordWriteInside _ _ _ _ _ (by decide) (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro bit hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp [show 8 * (i - 8) + bit < 64 by omega, hb,
      show 64 + (8 * (i - 8) + bit) = 8 * i + bit by omega]

theorem writeDigest_byte (m : Mem) (a : Val) (x y : BitVec 128) (i : Fin 32) :
    (writeDigest m a x y).read (a + BitVec.ofNat 64 i.val) =
      if i.val < 16 then x.extractLsb' (8 * i.val) 8 else y.extractLsb' (8 * (i.val - 16)) 8 := by
  unfold writeDigest
  split
  next h =>
    rw [writeVector_frame, vectorWriteByte _ _ _ _ h]
    intro j hj
    change a + BitVec.ofNat 64 i.val ≠ a + BitVec.ofNat 64 16 + BitVec.ofNat 64 j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sameBase a _ _ (by omega) (by omega) (by omega)
  next h =>
    have inside := i.isLt
    rw [show a + BitVec.ofNat 64 i.val = a + 16 + BitVec.ofNat 64 (i.val - 16) by
      change a + BitVec.ofNat 64 i.val = a + BitVec.ofNat 64 16 + BitVec.ofNat 64 (i.val - 16)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i.val - 16) = i.val by omega]]
    exact vectorWriteByte _ _ _ _ (by omega)

set_option maxHeartbeats 1600000 in
private theorem interleaved_byte (a b c d : BitVec 32) (i : Fin 16) :
    (digestHalf a b c d).extractLsb' (8 * i.val) 8 =
      let words : Vector (BitVec 32) 4 := #v[a,b,c,d]
      words[i.val / 4]'(by have := i.isLt; omega) |>.extractLsb' (24 - 8 * (i.val % 4)) 8 := by
  simp only [digestHalf, shuffleMask, X86.vshufbApply, X86.vshufbAux, Nat.reduceMul]
  simp (config := {decide := true}) only [BitVec.reduceExtractLsb', BitVec.reduceToNat,
    Nat.reduceMod, if_false]
  unfold shaPack
  fin_cases i <;> bv_kernel

private def digestVectorByte (h : Spec.State) (i : Fin 32) : UInt8 :=
  UInt8.ofNat ((h.words[i.val / 4]'(by have := i.isLt; omega)).toNat / 2 ^ (24 - 8 * (i.val % 4)) % 256)

private theorem digestVectorByte_extract (h : Spec.State) (i : Fin 32) :
    (digestVectorByte h i).toBitVec =
      (h.words[i.val / 4]'(by have := i.isLt; omega)).extractLsb' (24 - 8 * (i.val % 4)) 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [digestVectorByte, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  exact Nat.mod_mod _ _

private theorem writeDigest_expected_byte (m : Mem) (dst : Val) (h : Spec.State) (i : Fin 32) :
    (writeDigest m dst (digestHalf h.a h.b h.c h.d) (digestHalf h.e h.f h.g h.h)).read
      (dst + BitVec.ofNat 64 i.val) = (digestVectorByte h i).toBitVec := by
  rw [writeDigest_byte, digestVectorByte_extract]
  by_cases early : i.val < 16
  · rw [if_pos early, interleaved_byte h.a h.b h.c h.d ⟨i.val, early⟩]
    fin_cases i <;> dsimp only at early <;> first | omega | simp [Spec.State.words]
  · rw [if_neg early, interleaved_byte h.e h.f h.g h.h ⟨i.val - 16, by have := i.isLt; omega⟩]
    fin_cases i <;> dsimp only at early <;> first | omega | simp [Spec.State.words]

def outputBytes (m : Mem) (dst : Val) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 32 => UInt8.ofNat (m.read (dst + BitVec.ofNat 64 i.val)).toNat⟩

/-- Reading the 32 bytes written by the native stores gives exactly the
digest byte array defined by the pinned specification. -/
theorem writeDigest_spec (m : Mem) (dst : Val) (h : Spec.State) :
    outputBytes (writeDigest m dst (digestHalf h.a h.b h.c h.d) (digestHalf h.e h.f h.g h.h)) dst =
      Spec.digest h := by
  let f := fun i : Fin 32 => UInt8.ofNat
    ((writeDigest m dst (digestHalf h.a h.b h.c h.d) (digestHalf h.e h.f h.g h.h)).read
      (dst + BitVec.ofNat 64 i.val)).toNat
  have each : f = digestVectorByte h := by
    funext i
    change UInt8.ofNat ((writeDigest m dst (digestHalf h.a h.b h.c h.d)
      (digestHalf h.e h.f h.g h.h)).read (dst + BitVec.ofNat 64 i.val)).toNat = digestVectorByte h i
    rw [writeDigest_expected_byte, UInt8.toNat_toBitVec, UInt8.ofNat_toNat]
  exact congrArg (fun bytes : Fin 32 → UInt8 => ByteArray.mk (Array.ofFn bytes)) each

end Crypto.X86_64.SHA
