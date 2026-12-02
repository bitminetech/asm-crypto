import Proofs.AES128CTR.Counter

namespace Crypto.AES128CTR

open Crypto.Reference (AES128Schedule CTRIncrement aes128CtrXor)
open EthLib.Cryptography.Aes (Block cipher ctr inc)

theorem ctr_byte (ciph : Block → Block) (width : Nat) (counter : Block) (input : ByteArray)
    (i : Nat) (inside : i < input.size) :
    (ctr ciph width counter input)[i]'(by rwa [EthLib.Cryptography.Aes.size_ctr]) =
      input[i] ^^^ (ciph (Nat.repeat (inc width) (i / 16) counter))[i % 16]'(by omega) := by
  have position : 16 * (i / 16) + i % 16 = i := by omega
  have lane : i % 16 < 16 := Nat.mod_lt _ (by decide)
  have total : i < (ctr ciph width counter input).data.toList.length := by
    simp only [Array.length_toList, ByteArray.size_data, EthLib.Cryptography.Aes.size_ctr]
    exact inside
  have payload : i < input.data.toList.length := by simpa only [Array.length_toList, ByteArray.size_data]
  have key : i % 16 < (ciph (Nat.repeat (inc width) (i / 16) counter)).toList.length := by
    simpa only [Vector.length_toList]
  have observed := congrArg (fun xs : List UInt8 => xs[i % 16]?)
    (EthLib.Cryptography.Aes.ctr_block ciph width counter input (i / 16))
  simp only [List.getElem?_take, if_pos lane, List.getElem?_drop, List.getElem?_zipWith,
    position, List.getElem?_eq_getElem total, List.getElem?_eq_getElem payload,
    List.getElem?_eq_getElem key] at observed
  simpa only [Array.getElem_toList, Vector.getElem_toList, ByteArray.getElem_eq_getElem_data] using
    (Option.some.inj observed)

def counterBlock (counter : CounterWords) (mode : CTRIncrement) (index : Nat) : Block :=
  (Nat.repeat (fun c => CounterWords.advance c mode) index counter).block

/-- Four blocks are staged per native call to the AES core. Only the bytes
requested by the caller are XORed, so the final batch may be partial. -/
def batchStream (schedule : AES128Schedule) (counter : CounterWords) (mode : CTRIncrement)
    (batch : Nat) : Vector UInt8 64 :=
  Vector.ofFn fun i =>
    (cipher 10 schedule (counterBlock counter mode (4 * batch + i.val / 16)))[i.val % 16]'(by omega)

theorem ctr_byte_batch (schedule : AES128Schedule) (counter : CounterWords) (mode : CTRIncrement)
    (input : ByteArray) (i : Nat) (inside : i < input.size) :
    (aes128CtrXor schedule counter.block input mode)[i]'(by rwa [Crypto.Reference.aes128CtrXor_size]) =
      input[i] ^^^ (batchStream schedule counter mode (i / 64))[i % 64]'(by omega) := by
  have block : 4 * (i / 64) + (i % 64) / 16 = i / 16 := by omega
  have byte : (i % 64) % 16 = i % 16 := by omega
  unfold aes128CtrXor
  rw [ctr_byte _ _ _ _ _ inside]
  simp only [batchStream, Vector.getElem_ofFn, block, byte, counterBlock, CounterWords.repeat_block]

end Crypto.AES128CTR
