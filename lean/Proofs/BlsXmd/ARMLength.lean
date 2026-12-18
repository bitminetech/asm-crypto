import Proofs.BlsXmd.ARMFields

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

def lengthHigh (n : Address) :=
  ((((n.truncate 32).zeroExtend 64) >>> (8 : Nat)).truncate 32).zeroExtend 64

theorem length_high_byte (n : Nat) (small : n ≤ maxLength) :
    (lengthHigh (BitVec.ofNat 64 n)).truncate 8 = (UInt8.ofNat (n/256)).toBitVec := by
  have h : n < 2^32 := by unfold maxLength at small;omega
  have eq : ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.truncate,BitVec.zeroExtend]
    omega
  unfold lengthHigh
  rw [eq]
  have byte := high_byte (BitVec.ofNat 64 n)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at byte
  rw [← byte]
  simp
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]

def triple (m : Memory) (p : Address) (a b c : UInt8) :=
  ((m.write8 p a.toBitVec).write8 (p+1) b.toBitVec).write8 (p+2) c.toBitVec

theorem triple_data (m : Memory) (p : Address) (a b c : UInt8) :
    Holds (triple m p a b c) p (ByteArray.mk #[a,b,c]) := by
  have h := append_byte (single_byte m p a) (by change 1 < 2^64;decide) b
  have g := append_byte h (by change 2 < 2^64;decide) c
  exact g

theorem triple_frame (m : Memory) (p : Address) (a b c : UInt8) :
    Writes m (triple m p a b c) p 3 := by
  have one := Writes.byte m p a.toBitVec
  have two := one.join (Writes.byte _ (addr p 1) b.toBitVec)
  exact two.join (Writes.byte _ (addr p (1+1)) c.toBitVec)

theorem put_length (s : CPU) (n : Nat) (small : n ≤ maxLength)
    (length : s.readReg64 .x21 = BitVec.ofNat 64 n) :
    Writes s.mem (putLenState s).mem (s.readReg64 .x10) 3 ∧
    Holds (putLenState s).mem (s.readReg64 .x10)
      (ByteArray.mk #[UInt8.ofNat (n/256),UInt8.ofNat n,0]) := by
  have mem : (putLenState s).mem =
      ((s.mem.write8 (s.readReg64 .x10) ((lengthHigh (s.readReg64 .x21)).truncate 8)).write8
        (s.readReg64 .x10+1) ((s.readReg64 .x21).truncate 8)).write8 (s.readReg64 .x10+2) 0#8 := rfl
  rw [mem,length,length_high_byte n small,trunc_nat]
  exact ⟨triple_frame _ _ _ _ 0,triple_data _ _ _ _ 0⟩

def zeroBlock := ByteArray.mk (Array.replicate 64 0)
def withLength (m : ByteArray) (n : Nat) :=
  zeroBlock ++ m ++ ByteArray.mk #[UInt8.ofNat (n/256),UInt8.ofNat n,0]

theorem length_size (m : ByteArray) (n : Nat) : (withLength m n).size = 67+m.size := by
  have z : zeroBlock.size = 64 := by decide
  simp only [withLength,ByteArray.size_append,z]
  change 64+m.size+3 = _
  omega

theorem length_data (s : CPU) (m : ByteArray) (p : Address) (n : Nat)
    (small : n ≤ maxLength) (bound : m.size+67 ≤ 2^64)
    (length : s.readReg64 .x21 = BitVec.ofNat 64 n)
    (cursor : s.readReg64 .x10 = addr p (64+m.size))
    (payload : Holds s.mem p (zeroBlock ++ m)) :
    Holds (putLenState s).mem p (withLength m n) := by
  have size : (zeroBlock ++ m).size = 64+m.size := by rw [ByteArray.size_append];rfl
  obtain ⟨w,v⟩ := put_length s n small length
  rw [cursor] at w v
  exact (w.before payload size.le (by omega)).append (by rw [size];exact v)

#print axioms length_high_byte
#print axioms triple_data
#print axioms triple_frame
#print axioms put_length
#print axioms length_size
#print axioms length_data

end Crypto.BlsXmd.ARM64
