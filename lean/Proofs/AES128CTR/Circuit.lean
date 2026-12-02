import Proofs.AES128CTR.CounterBatch
import Proofs.AES128CTR.SchedulePlanes

namespace Crypto.AES128CTR

open Crypto.Reference (AES128Key CTRIncrement aes128Expand aes128CtrXor)
open EthLib.Cryptography.Aes (cipher inc)

def advanceCounter (counter : CounterWords) (mode : CTRIncrement) (n : Nat) : CounterWords :=
  Nat.repeat (fun c => CounterWords.advance c mode) n counter

private theorem repeat_split {α : Type} (f : α → α) (initial : α) (m n : Nat) :
    Nat.repeat f n (Nat.repeat f m initial) = Nat.repeat f (m + n) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change f (Nat.repeat f n (Nat.repeat f m initial)) = f (Nat.repeat f (m + n) initial)
    rw [ih]

def batchCircuit (key : AES128Key) (counter : CounterWords) (mode : CTRIncrement) (batch : Nat) :
    Vector UInt8 64 :=
  let words := batchEncryption (schedulePlanes key) (advanceCounter counter mode (4 * batch)) mode
  Vector.ofFn fun i =>
    (blockInWords words ⟨i.val / 16, by have := i.isLt; omega⟩)[i.val % 16]'(by omega)

theorem batchCircuit_ref (key : AES128Key) (counter : CounterWords) (mode : CTRIncrement) (batch : Nat) :
    batchCircuit key counter mode batch = batchStream (aes128Expand key) counter mode batch := by
  apply Vector.ext
  intro i hi
  simp only [batchCircuit, batchStream, Vector.getElem_ofFn]
  rw [batchEncryption_block (schedulePlanes key) (aes128Expand key) _ mode ⟨i / 16, by omega⟩
    (fun round => schedulePlanes_block key round _)]
  simp only [advanceCounter, counterBlock, CounterWords.repeat_block, repeat_split]

/-- The CTR circuit consumes exactly the requested byte count, using one
four-block AES batch for each group of up to 64 bytes. -/
def ctrCircuit (key : AES128Key) (counter : CounterWords) (mode : CTRIncrement) (input : ByteArray) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin input.size =>
    input[i.val] ^^^ (batchCircuit key counter mode (i.val / 64))[i.val % 64]'(by omega))⟩

theorem ctrCircuit_ref (key : AES128Key) (counter : CounterWords) (mode : CTRIncrement) (input : ByteArray) :
    ctrCircuit key counter mode input = aes128CtrXor (aes128Expand key) counter.block input mode := by
  apply ByteArray.ext
  apply Array.ext
  · simp [ctrCircuit, ByteArray.size_data, Crypto.Reference.aes128CtrXor_size]
  · intro i left right
    have inside : i < input.size := by simpa only [ctrCircuit, Array.size_ofFn] using left
    simp only [ctrCircuit, Array.getElem_ofFn, batchCircuit_ref]
    exact (ctr_byte_batch (aes128Expand key) counter mode input i inside).symm

end Crypto.AES128CTR
