import Reference.SHA512Final

namespace Crypto.Reference.SHA512Update

open Crypto.Reference.SHA512Block (State Word)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks)
open Crypto.Reference.SHA512Final (Input)

def pending (input : Input) (message : Array UInt8) : Array UInt8 :=
  input.tail.toArray ++ message

def count (input : Input) (message : Array UInt8) : Word :=
  input.count + BitVec.ofNat 64 message.size

theorem count_exact (input : Input) (message : Array UInt8)
    (fit : input.count.toNat + message.size < 2 ^ 64) :
    (count input message).toNat = input.count.toNat + message.size := by
  have sizeFit : message.size < 2 ^ 64 := by omega
  simp only [count, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt sizeFit]

theorem pending_remainder (input : Input) (message : Array UInt8)
    (fit : input.count.toNat + message.size < 2 ^ 64) :
    (pending input message).size % 128 = (count input message).toNat % 128 := by
  rw [count_exact input message fit]
  simp only [pending, Array.size_append, Vector.size_toArray]
  omega

def chain (input : Input) (message : Array UInt8) : State :=
  let bytes := pending input message
  compressBlocks input.chain (readBlocks bytes (bytes.size / 128))

def tail (input : Input) (message : Array UInt8)
    (fit : input.count.toNat + message.size < 2 ^ 64) :
    Vector UInt8 ((count input message).toNat % 128) :=
  let bytes := pending input message
  Vector.ofFn fun i =>
    bytes[128 * (bytes.size / 128) + i.val]'(by
      have within : i.val < bytes.size % 128 :=
        Nat.lt_of_lt_of_eq i.isLt (pending_remainder input message fit).symm
      omega)

/-- The live streaming state after accepting a fresh byte string. -/
def update (input : Input) (message : Array UInt8)
    (fit : input.count.toNat + message.size < 2 ^ 64) : Nat × Input :=
  (0, ⟨chain input message, count input message, tail input message fit⟩)

theorem empty_chain (input : Input) : chain input #[] = input.chain := by
  have short : input.count.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  simp [chain, pending, Nat.div_eq_of_lt short, readBlocks, compressBlocks]

theorem empty_count (input : Input) : count input #[] = input.count := by
  simp [count]

end Crypto.Reference.SHA512Update
