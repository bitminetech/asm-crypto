import Proofs.BlsFpSqrt.ARMComparePair
import Proofs.Poly1305.ARM64Init

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFpNeg.ARM64 (readWords)

def pairInstructions : Nat → List Instr
  | 0 => []
  | n + 1 => pairInstructions n ++ comparePair

def accumulate (m : Memory) (left right seed : Word) : Nat → Word
  | 0 => seed
  | n + 1 =>
    let offset := BitVec.ofNat 64 (16 * n)
    let low := diff m (left + offset) (right + offset)
    let high := diff m (left + offset + 8#64) (right + offset + 8#64)
    accumulate m left right seed n ||| low ||| high

structure Scanned (s out : State) (n : Nat) : Prop where
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  destination : out.readReg64 .x19 = s.readReg64 .x19
  source : out.readReg64 .x20 = s.readReg64 .x20
  link : out.readReg64 .lr = s.readReg64 .lr
  live : out.status = s.status
  pc : out.pc = s.pc + BitVec.ofNat 64 (24 * n)
  left : out.readReg64 .x13 = s.readReg64 .x13 + BitVec.ofNat 64 (16 * n)
  right : out.readReg64 .x14 = s.readReg64 .x14 + BitVec.ofNat 64 (16 * n)
  difference : out.readReg64 .x15 =
    accumulate s.mem (s.readReg64 .x13) (s.readReg64 .x14) (s.readReg64 .x15) n

def ReadPairs (m : Memory) (p : Word) (n : Nat) : Prop :=
  ∀ i < n, m.canRead (p + BitVec.ofNat 64 (16 * i)) 8 = true ∧
    m.canRead (p + BitVec.ofNat 64 (16 * i) + 8#64) 8 = true

theorem scan (n : Nat) (s : State) (left : ReadPairs s.mem (s.readReg64 .x13) n)
    (right : ReadPairs s.mem (s.readReg64 .x14) n) :
    Scanned s (runDecoded (pairInstructions n) s) n := by
  induction n with
  | zero =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [runDecoded, pairInstructions], by simp [runDecoded, pairInstructions], by simp [runDecoded, pairInstructions], rfl⟩
  | succ n ih =>
    let mid := runDecoded (pairInstructions n) s
    have before : Scanned s mid n := ih
      (fun i h => left i (Nat.lt_succ_of_lt h)) (fun i h => right i (Nat.lt_succ_of_lt h))
    obtain ⟨l0, l1⟩ := left n (Nat.lt_succ_self _)
    obtain ⟨r0, r1⟩ := right n (Nat.lt_succ_self _)
    have next := compare_pair mid
      (by rw [before.memory, before.left]; exact l0)
      (by rw [before.memory, before.left]; exact l1)
      (by rw [before.memory, before.right]; exact r0)
      (by rw [before.memory, before.right]; exact r1)
    rw [pairInstructions, run_append]
    refine ⟨next.memory.trans before.memory, next.stack.trans before.stack,
      next.destination.trans before.destination, next.source.trans before.source,
      next.link.trans before.link, next.live.trans before.live, ?_, ?_, ?_, ?_⟩
    · rw [next.pc, before.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [next.left, before.left, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [next.right, before.right, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [next.difference, before.difference, before.memory, before.left, before.right]
      rfl

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def scanEvents (pc sp src dst : Word) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => scanEvents pc sp src dst n ++
    comparePairEvents (pc + BitVec.ofNat 64 (24 * n)) sp
      (src + BitVec.ofNat 64 (16 * n)) (dst + BitVec.ofNat 64 (16 * n))

theorem scan_events (n : Nat) (s : State) (left : ReadPairs s.mem (s.readReg64 .x13) n)
    (right : ReadPairs s.mem (s.readReg64 .x14) n) :
    decodedEvents (pairInstructions n) s = scanEvents s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := runDecoded (pairInstructions n) s
    have l := fun i h => left i (Nat.lt_succ_of_lt h)
    have r := fun i h => right i (Nat.lt_succ_of_lt h)
    have before : Scanned s mid n := scan n s l r
    obtain ⟨l0, l1⟩ := left n (Nat.lt_succ_self _)
    obtain ⟨r0, r1⟩ := right n (Nat.lt_succ_self _)
    have next := compare_pair_events mid
      (by rw [before.memory, before.left]; exact l0)
      (by rw [before.memory, before.left]; exact l1)
      (by rw [before.memory, before.right]; exact r0)
      (by rw [before.memory, before.right]; exact r1)
    rw [pairInstructions, decodedEvents_append, ih l r, next, before.pc, before.stack, before.left, before.right]
    rfl

theorem accumulate_three (m : Memory) (left right : Word) :
    accumulate m left right 0#64 3 = differences (readWords m left) (readWords m right) := by
  simp [accumulate, diff, differences, readWords, BitVec.add_assoc]

end Crypto.BlsFpSqrt.ARM64
