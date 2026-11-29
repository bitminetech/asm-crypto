import Proofs.Keccak256.RoundProgram
import Proofs.Keccak256.Sponge
import Mathlib.Tactic.IntervalCases

namespace Crypto.Keccak256

open EthLib.Cryptography.Hash.Keccak

def stateLane (state : State) : Nat → UInt64
  | 0 => state.a0 | 1 => state.a1 | 2 => state.a2 | 3 => state.a3 | 4 => state.a4
  | 5 => state.a5 | 6 => state.a6 | 7 => state.a7 | 8 => state.a8 | 9 => state.a9
  | 10 => state.a10 | 11 => state.a11 | 12 => state.a12 | 13 => state.a13 | 14 => state.a14
  | 15 => state.a15 | 16 => state.a16 | 17 => state.a17 | 18 => state.a18 | 19 => state.a19
  | 20 => state.a20 | 21 => state.a21 | 22 => state.a22 | 23 => state.a23 | 24 => state.a24
  | _ => 0

theorem stateLane_ext {a b : State} (lanes : ∀ i < 25, stateLane a i = stateLane b i) :
    a = b := by
  have unpack (state : State) : ofLanes (stateLane state) = state := by cases state; rfl
  rw [← unpack a, ← unpack b]
  unfold ofLanes
  congr 1 <;> apply lanes <;> decide

theorem stateLane_ofLanes (lanes : Nat → UInt64) {i : Nat} (inside : i < 25) :
    stateLane (ofLanes lanes) i = lanes i := by
  interval_cases i <;> rfl

theorem stateLane_absorb (state : State) (read : Nat → UInt64) (start : Nat)
    {i : Nat} (inside : i < 25) :
    stateLane (Internal.absorbBlock RATE_256 state read start) i =
      stateLane state i ^^^ Internal.blockLane RATE_256 read start i := by
  interval_cases i <;> rfl

theorem absorb_words (before after : Nat → UInt64) (read : Nat → UInt64) (start : Nat)
    (changed : ∀ i < 25, after i = before i ^^^ (if i < 17 then read (start + 8 * i) else 0)) :
    ofLanes after = Internal.absorbBlock RATE_256 (ofLanes before) read start := by
  apply stateLane_ext
  intro i inside
  rw [stateLane_absorb _ _ _ inside, stateLane_ofLanes _ inside, stateLane_ofLanes _ inside,
    changed i inside]
  unfold Internal.blockLane
  by_cases within : i < 17
  · have fit : 8 * i + 8 ≤ RATE_256 := by change 8 * i + 8 ≤ 136; omega
    simp only [if_pos within, if_pos fit]
  · have past : ¬ 8 * i + 8 ≤ RATE_256 := by change ¬ 8 * i + 8 ≤ 136; omega
    simp only [if_neg within, if_neg past]

set_option maxHeartbeats 1700000 in
theorem stateLane_xor (state : State) (value : UInt64) {atLane i : Nat}
    (atState : atLane < 25) (inside : i < 25) :
    stateLane (state.xorLane atLane value) i =
      stateLane state i ^^^ (if i = atLane then value else 0) := by
  interval_cases atLane <;> interval_cases i <;> simp [State.xorLane, stateLane]

def paddingLane (position lane : Nat) (byte : UInt8) : UInt64 :=
  if lane = position / 8 then byte.toUInt64 <<< (8 * (position % 8)).toUInt64 else 0

theorem stateLane_padding (state : State) (byte : UInt8) {position i : Nat}
    (atBlock : position < RATE_256) (inside : i < 25) :
    stateLane (Internal.xorBlockByte RATE_256 state position byte) i =
      stateLane state i ^^^ paddingLane position i byte := by
  have fit : 8 * (position / 8) + 8 ≤ RATE_256 := by
    change position < 136 at atBlock
    change 8 * (position / 8) + 8 ≤ 136
    omega
  have laneBound : position / 8 < 25 := by
    change 8 * (position / 8) + 8 ≤ 136 at fit
    omega
  rw [Internal.xorBlockByte, if_pos fit, stateLane_xor state _ laneBound inside]
  by_cases same : i = position / 8 <;> simp [paddingLane, same]

/-- The final stack block, after copying the remainder into a zeroed buffer
and XORing the two padding bytes. The truncated read zero-fills past the
message. The padding bytes can be in the same lane or in the same byte. -/
def finalLane (message : ByteArray) (i : Nat) : UInt64 :=
  Internal.laneAt message (RATE_256 * (message.size / RATE_256) + 8 * i) ^^^
    paddingLane (message.size % RATE_256) i 1 ^^^ paddingLane (RATE_256 - 1) i 0x80

theorem absorb_final_words (message : ByteArray) :
    Internal.absorbBlock RATE_256 (afterBlocks message (message.size / RATE_256))
      (fun offset => finalLane message (offset / 8)) 0 = beforeFinalPermutation message := by
  apply stateLane_ext
  intro i inside
  have tail : message.size % RATE_256 < RATE_256 := Nat.mod_lt _ (by decide)
  have last : RATE_256 - 1 < RATE_256 := by decide
  unfold beforeFinalPermutation
  rw [stateLane_absorb _ _ _ inside, stateLane_padding _ _ last inside,
    stateLane_padding _ _ tail inside, stateLane_absorb _ _ _ inside]
  by_cases within : 8 * i + 8 ≤ RATE_256
  · have divided : (8 * i) / 8 = i := by omega
    simp [Internal.blockLane, within, finalLane, divided, UInt64.xor_assoc]
  · have pastTail : i ≠ (message.size % RATE_256) / 8 := by
      change message.size % 136 < 136 at tail
      change ¬8 * i + 8 ≤ 136 at within
      change i ≠ (message.size % 136) / 8
      omega
    have pastLast : i ≠ (RATE_256 - 1) / 8 := by
      change ¬8 * i + 8 ≤ 136 at within
      change i ≠ 16
      omega
    simp [Internal.blockLane, within, paddingLane, pastTail, pastLast]

end Crypto.Keccak256
