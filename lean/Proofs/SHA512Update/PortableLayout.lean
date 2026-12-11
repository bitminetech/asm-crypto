import Reference.SHA256
import Proofs.SHA512Update.EthLibUpdate
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Reference.SHA512Update

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Blocks (writeState)
open Crypto.Reference.SHA512Final (Input)
open EthLib.Base.ByteOrder (ofLE toLE)

def countBytes (state : Input) : Vector UInt8 8 :=
  toLE 8 state.count.toNat

def liveBytes (state : Input) : Array UInt8 :=
  (writeState state.chain).toArray ++ (countBytes state).toArray ++ state.tail.toArray

theorem liveBytes_size (state : Input) : (liveBytes state).size = 72 + state.count.toNat % 128 := by
  simp [liveBytes, ← Nat.add_assoc]

theorem countBytes_exact (state : Input) : ofLE (countBytes state) = state.count.toNat := by
  unfold countBytes
  rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt state.count.isLt]

theorem liveBytes_chain (state : Input) (i : Fin 64) :
    (liveBytes state)[i.val]'(by rw [liveBytes_size]; have := i.isLt; omega) =
      (writeState state.chain)[i.val] := by
  unfold liveBytes
  rw [Array.getElem_append_left, Array.getElem_append_left] <;> (simp <;> (have := i.isLt; omega))

theorem liveBytes_count (state : Input) (i : Fin 8) :
    (liveBytes state)[64 + i.val]'(by rw [liveBytes_size]; have := i.isLt; omega) =
      (countBytes state)[i.val] := by
  unfold liveBytes
  rw [Array.getElem_append_left, Array.getElem_append_right]
  · simp
  · simp
  · simp
    have := i.isLt
    omega

theorem liveBytes_tail (state : Input) (i : Fin (state.count.toNat % 128)) :
    (liveBytes state)[72 + i.val]'(by rw [liveBytes_size]; have := i.isLt; omega) =
      state.tail[i.val] := by
  unfold liveBytes
  rw [Array.getElem_append_right] <;> simp

def updateByteList (input : Input) (message : ByteList)
    (fit : input.count.toNat + message.bytes.size < 2 ^ 64) : Nat × Input :=
  update input message.bytes.data fit

theorem updateByteList_spec (input : Input) (message : ByteList)
    (fit : input.count.toNat + message.bytes.size < 2 ^ 64) :
    let out := updateByteList input message fit
    out.1 = 0 ∧ out.2.chain = ethLibChain input message.bytes.data ∧
      ofLE (countBytes out.2) = input.count.toNat + message.bytes.size ∧
      ∀ i : Fin (out.2.count.toNat % 128),
        out.2.tail[i.val] = (pending input message.bytes.data)[128 * ((pending input message.bytes.data).size / 128) + i.val]'(by
          have within : i.val < (pending input message.bytes.data).size % 128 :=
            Nat.lt_of_lt_of_eq i.isLt (pending_remainder input message.bytes.data fit).symm
          omega) := by
  dsimp only [updateByteList, update]
  refine ⟨rfl, (seeded_chain_agrees _ _).symm, ?_, ?_⟩
  · rw [countBytes_exact]
    exact count_exact _ _ fit
  · intro i
    simp [tail]

end Crypto.Reference.SHA512Update
