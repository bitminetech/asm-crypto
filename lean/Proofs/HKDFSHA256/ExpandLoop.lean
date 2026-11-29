import Proofs.HKDFSHA256.Reference

namespace Crypto.Reference

open EthLib.Cryptography.Hash

/-- Bytes written after the first `iteration` blocks, including a possible
partial final block. -/
def hkdfPrefix (prk info : ByteArray) (length iteration : Nat) : ByteArray :=
  (Hkdf.blocks prk info iteration).extract 0 length

@[simp] theorem hkdfPrefix_size (prk info : ByteArray) (length iteration : Nat) :
    (hkdfPrefix prk info length iteration).size = min length (32 * iteration) := by
  unfold hkdfPrefix
  rw [ByteArray.size_extract, Hkdf.blocks_size]
  rfl

@[simp] theorem hkdfPrefix_zero (prk info : ByteArray) (length : Nat) :
    hkdfPrefix prk info length 0 = ByteArray.empty := by
  simp [hkdfPrefix, Hkdf.blocks]

theorem hkdfPrefix_complete (prk info : ByteArray) (length : Nat) :
    hkdfPrefix prk info length (hkdfBlockCount length) = hkdfExpandBytes prk info length := rfl

theorem hkdfMoreBlocks (length iteration : Nat) :
    32 * iteration < length ↔ iteration < hkdfBlockCount length := by
  unfold hkdfBlockCount
  omega

theorem hkdfBlockCount_bound (length : Nat) (valid : length ≤ hkdfMaxLength) :
    hkdfBlockCount length ≤ 255 := by
  unfold hkdfBlockCount hkdfMaxLength at *
  omega

theorem hkdfCounter_bound (length iteration : Nat) (valid : length ≤ hkdfMaxLength)
    (more : 32 * iteration < length) : iteration + 1 < 256 := by
  have bound := hkdfBlockCount_bound length valid
  have next := (hkdfMoreBlocks length iteration).mp more
  omega

private theorem extract_prefix_cap (a : ByteArray) (n : Nat) :
    a.extract 0 n = a.extract 0 (min n a.size) := by
  have cap := ByteArray.extract_extract (a := a) (i := 0) (j := a.size) (k := 0) (l := n)
  simpa only [ByteArray.extract_zero_size, Nat.zero_add] using cap

/-- A machine copy appends exactly the remaining requested bytes or one
digest, whichever is smaller. -/
theorem hkdfPrefix_step (prk info : ByteArray) (length iteration : Nat) :
    hkdfPrefix prk info length (iteration + 1) =
      hkdfPrefix prk info length iteration ++
        (Hkdf.block prk info (iteration + 1)).extract 0 (min (length - 32 * iteration) 32) := by
  change (Hkdf.blocks prk info iteration ++ Hkdf.block prk info (iteration + 1)).extract 0 length = _
  have previous : (Hkdf.blocks prk info iteration).size = 32 * iteration :=
    Hkdf.blocks_size prk info iteration
  have next : (Hkdf.block prk info (iteration + 1)).size = 32 :=
    Hmac.hmac_size _ _
  rw [ByteArray.extract_append, previous, Nat.zero_sub, extract_prefix_cap (Hkdf.block _ _ _) _, next]
  rfl

theorem hkdfBlockInner_hash_length (prk info : ByteList) (iteration capacity : Nat)
    (infoBound : info.bytes.size < 2 ^ 61 - 97) :
    (hkdfBlockInner prk info iteration capacity).bytes.size < 2 ^ 61 := by
  rw [hkdfBlockInner_size]
  split <;> omega

theorem hkdfExpand_status_two (prk info : ByteList) (length scratchCapacity outputCapacity : Nat) :
    (hkdfExpand prk info length scratchCapacity outputCapacity).status = 2 ↔ hkdfMaxLength < length := by
  unfold hkdfExpand
  split <;> rename_i bound
  · simp [HkdfExpandResult.status, bound]
  · split <;> simp [HkdfExpandResult.status, bound]

theorem hkdfExpand_status_one (prk info : ByteList) (length scratchCapacity outputCapacity : Nat) :
    (hkdfExpand prk info length scratchCapacity outputCapacity).status = 1 ↔
      length ≤ hkdfMaxLength ∧
        (scratchCapacity < hkdfExpandScratchRequired info ∨ outputCapacity < hkdfExpandOutputRequired length) := by
  unfold hkdfExpand
  split <;> rename_i bound
  · simp [HkdfExpandResult.status, Nat.not_le.mpr bound]
  · split <;> rename_i capacities <;> simp [HkdfExpandResult.status, Nat.le_of_not_gt bound, capacities]

end Crypto.Reference

namespace Crypto.HKDFSHA256

/-- Compose checked native iterations until the public maximum is reached.
The invariant supplies the previous digest, output prefix and call resources
at each loop header. Each ISA discharges the individual transition. -/
theorem repeat_verified {State Event : Type}
    (runs : State → List Event → State → Prop)
    (empty : ∀ s, runs s [] s)
    (append : ∀ {s t u xs ys}, runs s xs t → runs t ys u → runs s (xs ++ ys) u)
    (invariant : Nat → State → Prop) (limit perBlock : Nat)
    (iteration : ∀ i < limit, ∀ s, invariant i s →
      ∃ out events, runs s events out ∧ invariant (i + 1) out ∧ events.length ≤ perBlock)
    (i fuel : Nat) (within : i + fuel = limit) (s : State) (ready : invariant i s) :
    ∃ out events, runs s events out ∧ invariant limit out ∧ events.length ≤ fuel * perBlock := by
  induction fuel generalizing i s with
  | zero =>
    have same : i = limit := by omega
    exact ⟨s, [], empty s, same ▸ ready, by simp⟩
  | succ n ih =>
    obtain ⟨next, front, first, nextInv, firstCount⟩ := iteration i (by omega) s ready
    obtain ⟨out, rest, later, finalInv, laterCount⟩ :=
      ih (i + 1) (by omega) next nextInv
    exact ⟨out, front ++ rest, append first later, finalInv, by
      rw [List.length_append, Nat.succ_mul]
      omega⟩

end Crypto.HKDFSHA256
