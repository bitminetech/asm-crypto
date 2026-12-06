import Proofs.SHA512Block.RISCV64RoundCursor

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.Reference.SHA512Block (State round)

def groupPrefix : Nat → List Op
  | 0 => []
  | n + 1 => groupPrefix n ++ roundOps n

def wordOffset (n : Nat) : Addr := BitVec.ofNat 64 (8 * n)

def RoundCursor.atWords (start : ReadCursor) (n : Nat) : ReadCursor :=
  {start with table := start.table + wordOffset n, message := start.message + wordOffset n}

def groupReference (start : ReadCursor) (init : State) : Nat → State
  | 0 => init
  | n + 1 =>
    let c := RoundCursor.atWords start n
    round (c.memory.read64 c.message) (c.memory.read64 c.table) (groupReference start init n)

private theorem advance_atWords (start : ReadCursor) (n : Nat) :
    (RoundCursor.atWords start n).advance = RoundCursor.atWords start (n + 1) := by
  have off : wordOffset (n + 1) = wordOffset n + 8#64 := by
    simp [wordOffset, Nat.mul_succ, BitVec.ofNat_add]
  simp [RoundCursor.atWords, ReadCursor.advance, off, BitVec.add_assoc]

theorem groupPrefix_effect (s : CPU) (n : Nat) :
    let out := execute (groupPrefix n) s
    cursor out = RoundCursor.atWords (cursor s) n ∧
      workingStateWith (roleRotation n) out = groupReference (cursor s) (workingState s) n := by
  induction n with
  | zero => exact ⟨by simp [groupPrefix, execute, RoundCursor.atWords, wordOffset], rfl⟩
  | succ n ih =>
    simp only [groupPrefix, execute_append]
    let middle := execute (groupPrefix n) s
    have cursorMid : cursor middle = RoundCursor.atWords (cursor s) n := ih.1
    have stateMid : workingStateWith (roleRotation n) middle =
        groupReference (cursor s) (workingState s) n := ih.2
    refine ⟨?_, ?_⟩
    · rw [round_cursor, cursorMid, advance_atWords]
    · rw [round_state, stateMid]
      change round ((cursor middle).memory.read64 (cursor middle).message)
        ((cursor middle).memory.read64 (cursor middle).table) _ = _
      rw [cursorMid]
      rfl

theorem rotateRoles_eight (r : Reg) : rotateRoles 8 r = r := by
  simp only [rotateRoles, rotateOnce]
  revert r; decide +kernel

theorem group_effect (s : CPU) :
    let out := execute (groupPrefix 8) s
    cursor out = RoundCursor.atWords (cursor s) 8 ∧
      workingState out = groupReference (cursor s) (workingState s) 8 := by
  simpa only [workingStateWith, roleRotation, rotateRoles_eight, workingState] using groupPrefix_effect s 8

end Crypto.SHA512Block.RISCV64
