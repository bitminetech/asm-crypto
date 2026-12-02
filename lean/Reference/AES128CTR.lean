import Reference.SHA256
import EthLib.Cryptography.Proofs.Aes.Ctr

namespace Crypto.Reference

open EthLib.Cryptography.Aes (Block Key cipher ctr keyExpansion)

abbrev AES128Key := Key .aes128
abbrev AES128Schedule := Vector EthLib.Cryptography.Aes.Word 44

inductive CTRIncrement
  | full
  | low32
  deriving DecidableEq

def CTRIncrement.width : CTRIncrement → Nat
  | .full => 128
  | .low32 => 32

def aes128Expand (key : AES128Key) : AES128Schedule :=
  keyExpansion 4 10 key

def aes128CtrXor (schedule : AES128Schedule) (counter : Block) (input : ByteArray)
    (increment : CTRIncrement) : ByteArray :=
  ctr (cipher 10 schedule) increment.width counter input

theorem aes128CtrXor_size (schedule : AES128Schedule) (counter : Block) (input : ByteArray)
    (increment : CTRIncrement) :
    (aes128CtrXor schedule counter input increment).size = input.size :=
  EthLib.Cryptography.Aes.size_ctr _ _ _ _

def aes128CtrRequired (input : ByteList) : Nat := 24 + input.bytes.size

def aes128Ctr (key : AES128Key) (counter : Block) (input : ByteList)
    (capacity : Nat) : Nat × Option ByteList :=
  if capacity < aes128CtrRequired input then (1, none)
  else (0, some ⟨capacity, 24, aes128CtrXor (aes128Expand key) counter input.bytes .full⟩)

theorem aes128Ctr_too_small (key : AES128Key) (counter : Block) (input : ByteList) (capacity : Nat)
    (small : capacity < aes128CtrRequired input) :
    aes128Ctr key counter input capacity = (1, none) := by
  simp only [aes128Ctr, if_pos small]

theorem aes128Ctr_success (key : AES128Key) (counter : Block) (input : ByteList) (capacity : Nat)
    (room : aes128CtrRequired input ≤ capacity) :
    ∃ output, aes128Ctr key counter input capacity = (0, some output) ∧
      output.WellFormed ∧ output.size = capacity ∧ output.offset = 24 ∧
      output.bytes = aes128CtrXor (aes128Expand key) counter input.bytes .full := by
  let output : ByteList := ⟨capacity, 24, aes128CtrXor (aes128Expand key) counter input.bytes .full⟩
  refine ⟨output, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [aes128Ctr, if_neg (Nat.not_lt.mpr room), output]
  · change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ capacity ∧
      (aes128CtrXor (aes128Expand key) counter input.bytes .full).size ≤ capacity - 24
    rw [aes128CtrXor_size]
    unfold aes128CtrRequired at room
    exact ⟨Nat.le_refl _, rfl, by omega, by omega⟩

end Crypto.Reference
