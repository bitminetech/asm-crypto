import Proofs.BlsFp2Sqrt.ARMCheckStep

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)

def compareLoop : Nat → List Instr
  | 0 => []
  | n + 1 => checkPair ++ compareLoop n

def diffFold (memory : Memory) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64
  | 0, _, _, acc => acc
  | n + 1, a, b, acc =>
      diffFold memory n (a + 8#64) (b + 8#64)
        (acc ||| (memory.read64 a ^^^ memory.read64 b))

def readableWords (memory : Memory) : Nat → BitVec 64 → Prop
  | 0, _ => True
  | n + 1, p => memory.canRead p 8 = true ∧ readableWords memory n (p + 8#64)

structure Checked (steps : Nat) (start finish : State) : Prop where
  memory : finish.mem = start.mem
  sp : finish.sp = start.sp
  live : finish.status = start.status
  first : finish.readReg64 .x13 = start.readReg64 .x13 + BitVec.ofNat 64 (8 * steps)
  second : finish.readReg64 .x14 = start.readReg64 .x14 + BitVec.ofNat 64 (8 * steps)
  difference : finish.readReg64 .x15 =
    diffFold start.mem steps (start.readReg64 .x13) (start.readReg64 .x14) (start.readReg64 .x15)
  counter : finish.readReg64 .x16 = 0#64
  pc : finish.pc = start.pc + if steps = 0 then 0#64 else 24#64

theorem check_loop (n : Nat) (s : State) (small : n < 2^64)
    (counter : s.readReg64 .x16 = BitVec.ofNat 64 n)
    (left : readableWords s.mem n (s.readReg64 .x13))
    (right : readableWords s.mem n (s.readReg64 .x14)) :
    Checked n s (runDecoded (compareLoop n) s) := by
  induction n generalizing s with
  | zero => simpa [compareLoop, runDecoded, diffFold] using
      (show Checked 0 s s from ⟨rfl, rfl, rfl, by simp, by simp, rfl, counter, by simp⟩)
  | succ n ih =>
    obtain ⟨left, leftRest⟩ := left
    obtain ⟨right, rightRest⟩ := right
    let t := runDecoded checkPair s
    have step := pair_state s left right
    have mem : t.mem = s.mem := by rw [show t = _ from step]; rfl
    have sp : t.sp = s.sp := by rw [show t = _ from step]; rfl
    have live : t.status = s.status := by rw [show t = _ from step]; rfl
    have first : t.readReg64 .x13 = s.readReg64 .x13 + 8#64 := by rw [show t = _ from step]; rfl
    have second : t.readReg64 .x14 = s.readReg64 .x14 + 8#64 := by rw [show t = _ from step]; rfl
    have diff : t.readReg64 .x15 = s.readReg64 .x15 ||| readComparison s := by
      rw [show t = _ from step]; rfl
    have count : t.readReg64 .x16 = BitVec.ofNat 64 n := by
      rw [show t = _ from step]
      change s.readReg64 .x16 - 1#64 = _
      rw [counter, BitVec.ofNat_add]
      bv_omega
    have pc : t.pc = s.pc + if n = 0 then 24#64 else 0#64 := by
      rw [show t = _ from step]
      change (if s.readReg64 .x16 = 1#64 then _ else _) = _
      have finished : BitVec.ofNat 64 (n + 1) = 1#64 ↔ n = 0 := by
        constructor
        · intro h
          have value := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at value
          omega
        · intro h
          subst n
          rfl
      rw [counter]
      by_cases last : n = 0
      · rw [if_pos (finished.mpr last), if_pos last]
      · rw [if_neg (fun h => last (finished.mp h)), if_neg last, BitVec.add_zero]
    have next := ih t (by omega) count
      (by rwa [mem, first]) (by rwa [mem, second])
    change Checked (n + 1) s (runDecoded (checkPair ++ compareLoop n) s)
    rw [run_append]
    refine ⟨next.memory.trans mem, next.sp.trans sp, next.live.trans live,
      ?_, ?_, ?_, next.counter, ?_⟩
    · rw [next.first, first, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm 8#64]
    · rw [next.second, second, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm 8#64]
    · rw [next.difference, mem, first, second, diff]
      rfl
    · rw [next.pc, pc]
      by_cases empty : n = 0 <;> simp [empty]

end Crypto.BlsFp2Sqrt.ARM64
