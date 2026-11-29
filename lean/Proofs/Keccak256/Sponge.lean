import Reference.Keccak256

namespace Crypto.Keccak256

open EthLib.Cryptography.Hash.Keccak

/-- Count rounds in the same order as the assembly and use the original
round indices to select the iota constants. -/
def roundLoop : Nat → Nat → State → State
  | 0, _, state => state
  | n + 1, i, state =>
    if h : i < ROUNDS then roundLoop n (i + 1) (round ⟨i, h⟩ state)
    else state

set_option maxRecDepth 4096 in
theorem roundLoop_eq (state : State) : roundLoop 24 0 state = keccakF state := by
  simp [keccakF, keccakF.roundsFrom, roundLoop, ROUNDS]

private def permutation (state : State) : Id State := pure (keccakF state)

private theorem absorbBlocks_snoc (read : Nat → UInt64) (n start : Nat) (state : State) :
    Id.run (Internal.absorbBlocks permutation RATE_256 read (n + 1) start state) =
      keccakF (Internal.absorbBlock RATE_256
        (Id.run (Internal.absorbBlocks permutation RATE_256 read n start state))
        read (start + RATE_256 * n)) := by
  induction n generalizing start state with
  | zero => rfl
  | succ n ih =>
    change Id.run (Internal.absorbBlocks permutation RATE_256 read (n + 1) (start + RATE_256)
        (keccakF (Internal.absorbBlock RATE_256 state read start))) = _
    rw [ih]
    change keccakF (Internal.absorbBlock RATE_256 _ read
      (start + RATE_256 + RATE_256 * n)) = keccakF (Internal.absorbBlock RATE_256 _
        read (start + RATE_256 * (n + 1)))
    have next : start + RATE_256 + RATE_256 * n = start + RATE_256 * (n + 1) := by
      rw [Nat.mul_succ]
      ac_rfl
    rw [next]
    rfl

def afterBlocks (message : ByteArray) (n : Nat) : State :=
  Id.run (Internal.absorbBlocks permutation RATE_256 (Internal.laneAt message) n 0 State.zero)

theorem afterBlocks_zero (message : ByteArray) : afterBlocks message 0 = State.zero := rfl

theorem afterBlocks_succ (message : ByteArray) (n : Nat) :
    afterBlocks message (n + 1) =
      keccakF (Internal.absorbBlock RATE_256 (afterBlocks message n)
        (Internal.laneAt message) (RATE_256 * n)) := by
  simpa only [afterBlocks, Nat.zero_add] using
    absorbBlocks_snoc (Internal.laneAt message) n 0 State.zero

/-- State after absorbing the message and XORing the final padding bytes.
The final block exists even when the input ends at a block boundary. -/
def beforeFinalPermutation (message : ByteArray) : State :=
  let n := message.size / RATE_256
  let state := Internal.absorbBlock RATE_256 (afterBlocks message n)
    (Internal.laneAt message) (RATE_256 * n)
  let state := Internal.xorBlockByte RATE_256 state (message.size % RATE_256) 1
  Internal.xorBlockByte RATE_256 state (RATE_256 - 1) 0x80

theorem reference_eq_squeeze (message : ByteArray) :
    keccak256 message = Internal.squeeze256 (keccakF (beforeFinalPermutation message)) := rfl

end Crypto.Keccak256
