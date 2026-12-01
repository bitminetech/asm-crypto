import Proofs.Poly1305.Bounds
import Proofs.ChaCha20.KernelBV
import Proofs.HMACSHA256.ARM64Memory
import Reference.Poly1305

namespace Crypto.Poly1305

abbrev Word := BitVec 64

def lowMask : Word := 0x0ffffffc0fffffff#64
def highMask : Word := 0x0ffffffc0ffffffc#64

def clampLow (w : Word) : Word := w &&& lowMask
def clampHigh (w : Word) : Word := w &&& highMask

theorem clampLow_lt (w : Word) : (clampLow w).toNat < 2 ^ 60 := by
  have less : (w.toNat &&& lowMask.toNat) ≤ lowMask.toNat := Nat.and_le_right
  rw [clampLow, BitVec.toNat_and]
  exact less.trans_lt (by decide)

theorem clampHigh_lt (w : Word) : (clampHigh w).toNat < 2 ^ 60 := by
  have less : (w.toNat &&& highMask.toNat) ≤ highMask.toNat := Nat.and_le_right
  rw [clampHigh, BitVec.toNat_and]
  exact less.trans_lt (by decide)

theorem clampHigh_divisible (w : Word) : (clampHigh w).toNat % 4 = 0 := by
  have cleared : ((clampHigh w).setWidth 2 : BitVec 2) = 0 := by
    unfold clampHigh highMask
    bv_kernel
  exact congrArg BitVec.toNat cleared

structure KeyWords where
  low : Word
  high : Word
  addLo : Word
  addHi : Word

def readKeyWords (m : Arm64.Memory) (p : Word) : KeyWords :=
  ⟨m.read64 p, m.read64 (p + 8#64), m.read64 (p + 16#64), m.read64 (p + 24#64)⟩

def initWord (key : KeyWords) : Nat → Word
  | 3 => clampLow key.low
  | 4 => clampHigh key.high
  | 5 =>
    let r := clampHigh key.high
    r + (r >>> 2)
  | 6 => key.addLo
  | 7 => key.addHi
  | _ => 0

def accValue (lo mid hi : Word) : Nat := limbs lo.toNat mid.toNat hi.toNat

def initStateMemory (m : Arm64.Memory) (p : Word) (key : KeyWords) : Arm64.Memory :=
  Crypto.HMACSHA256.ARM64.writeWords m p (initWord key) 8

set_option maxHeartbeats 2000000 in
theorem initStateMemory_limb (m : Arm64.Memory) (p : Word) (key : KeyWords) (i : Nat) (inside : i < 8) :
    (initStateMemory m p key).read64 (p + BitVec.ofNat 64 (8 * i)) = initWord key i :=
  Crypto.HMACSHA256.ARM64.writeWords_word m p (initWord key) 8 i inside (by decide)

theorem initStateMemory_frame (m : Arm64.Memory) (p : Word) (key : KeyWords) (a : Word)
    (outside : 64 ≤ (a - p).toNat) :
    (initStateMemory m p key).cells a = m.cells a :=
  Crypto.HMACSHA256.ARM64.writeWords_outside m p (initWord key) 8 a outside

theorem clampHigh_scaled (w : Word) :
    (clampHigh w + (clampHigh w >>> (2 : Nat))).toNat = (clampHigh w).toNat + (clampHigh w).toNat / 4 := by
  have bound := clampHigh_lt w
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  omega

end Crypto.Poly1305
