import Proofs.BlsKeyCacheFill.Bounds

namespace Crypto.BlsKeyCacheFill

open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Base.ByteOrder (ofLE)

def difference (a b : Words) : Word :=
  (a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) |||
    (a.w3 ^^^ b.w3) ||| (a.w4 ^^^ b.w4) ||| (a.w5 ^^^ b.w5)

theorem difference_zero (a b : Words) : difference a b = 0#64 ↔ a.bytes = b.bytes := by
  have eq : difference a b = 0#64 ↔ a = b := by
    cases a
    cases b
    simp only [difference,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,Words.mk.injEq,and_assoc]
  rw [eq]
  refine ⟨fun h => by rw [h],fun h => ?_⟩
  have values := congrArg ofLE h
  rw [ofLE_words,ofLE_words] at values
  cases a
  cases b
  simp only [Words.value,Crypto.X25519.Add.B,Nat.reducePow] at values
  simp only [Words.mk.injEq,← BitVec.toNat_inj]
  omega

def compareAt (m : Arm64.Memory) (slot key : Word) :=
  difference (readWords m (slot+8#64)) (readWords m key)

theorem Request.hit_iff (r : Request) (m : Arm64.Memory) (i : Nat) :
    (r.entryAt m i).hit (r.keyAt m i) ↔ m.read64 (r.slot i).base ≠ 0#64 ∧
    compareAt m (r.slot i).base (r.input i).base = 0#64 := by
  rw [compareAt,difference_zero]
  rfl

theorem Request.input_address (r : Request) (i : Nat) :
    (r.input i).base = r.args.keys + BitVec.ofNat 64 i * BitVec.ofNat 64 r.stride := by
  simp [input,Nat.mul_comm r.stride,BitVec.ofNat_mul]

theorem Request.slot_address (r : Request) (i : Nat) :
    (r.slot i).base = r.args.cache + BitVec.ofNat 64 r.offset + BitVec.ofNat 64 i * 152#64 := by
  simp [slot,cache,Crypto.HMACSHA256.regionSlice,Nat.mul_comm 152,BitVec.ofNat_mul,
    BitVec.ofNat_add,BitVec.add_assoc]

end Crypto.BlsKeyCacheFill
