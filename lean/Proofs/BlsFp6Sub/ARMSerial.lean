import Proofs.BlsFp6Sub.ARMEffects
import Proofs.BlsFp6Sub.Memory
import Proofs.Poly1305.ARM64Local

namespace Crypto.BlsFp6Sub.ARM64

open Crypto.Baseline (Region)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset)
open Crypto.Poly1305.ARM64 (run_append sequential localInstruction local_running_before linear_pc)
open Crypto.AES128CTR.ARM64 (decoded_register_frame preservesRegisters)
open Crypto.BlsFpSub (subtractResidues)

def resultAddr (s : Arm64.State) : Word := s.readReg64 .x0
def leftAddr (s : Arm64.State) : Word := s.readReg64 .x1
def rightAddr (s : Arm64.State) : Word := s.readReg64 .x2
def table (s : Arm64.State) : Region := ⟨s.pc + BitVec.ofInt 64 arm64ReferenceDelta, 48⟩

structure Boundary (s : Arm64.State) : Prop where
  live : s.status = .Running
  destination : (fullRegion (resultAddr s)).Valid
  left : (fullRegion (leftAddr s)).Valid
  right : (fullRegion (rightAddr s)).Valid
  aliasLeft : resultAddr s = leftAddr s ∨ (fullRegion (resultAddr s)).Disjoint (fullRegion (leftAddr s))
  aliasRight : resultAddr s = rightAddr s ∨ (fullRegion (resultAddr s)).Disjoint (fullRegion (rightAddr s))
  tableValid : (table s).Valid
  tableSeparate : (fullRegion (resultAddr s)).Disjoint (table s)
  tableBytes : readWords s.mem (table s).base = modulusWords
  tableRead : Reads s.mem (table s).base
  leftRead : ∀ i, Reads s.mem (laneRegion (leftAddr s) i).base
  rightRead : ∀ i, Reads s.mem (laneRegion (rightAddr s) i).base
  resultWrite : ∀ i, Writes s.mem (laneRegion (resultAddr s) i).base
  leftCanonical : ∀ i, (readWords s.mem (laneRegion (leftAddr s) i).base).value < modulus
  rightCanonical : ∀ i, (readWords s.mem (laneRegion (rightAddr s) i).base).value < modulus

def laneAnswer (s : Arm64.State) (lane : Fin 6) : Words :=
  subtractResidues (readWords s.mem (laneRegion (leftAddr s) lane).base)
    (readWords s.mem (laneRegion (rightAddr s) lane).base)

def prefixMemory (s : Arm64.State) (n : Nat) : Arm64.Memory :=
  writePrefix s.mem (resultAddr s) (laneAnswer s) n

def phasePrefix : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => if bound : n < 6 then phasePrefix n ++ phase ⟨n, bound⟩ else phasePrefix n

private theorem code_shape : code = phasePrefix 6 ++ [.ret .lr] := by decide +kernel

private def kept (r : Nat) : Bool := decide (r ≤ 2 ∨ r = 30)

private theorem phase_registers (lane : Fin 6) (s : Arm64.State) :
    let out := runDecoded (phase lane) s
    resultAddr out = resultAddr s ∧ leftAddr out = leftAddr s ∧ rightAddr out = rightAddr s ∧
      out.readReg64 .lr = s.readReg64 .lr := by
  have form : (phase lane).all (preservesRegisters kept) = true := by
    fin_cases lane <;> decide +kernel
  have frame := decoded_register_frame kept (phase lane) s form
  exact ⟨frame.regs 0 (by decide), frame.regs 1 (by decide), frame.regs 2 (by decide),
    frame.regs 30 (by decide)⟩

private theorem live_before (body : List Arm64.Instr) (s : Arm64.State)
    (legal : body.all (fun i => localInstruction i && sequential i) = true)
    (live : (runDecoded body s).status = .Running) : s.status = .Running := by
  induction body generalizing s with
  | nil => exact live
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at legal
    exact local_running_before i legal.1.1 s (ih _ legal.2 live)

private theorem linear_body (body : List Arm64.Instr) (s : Arm64.State)
    (legal : body.all (fun i => localInstruction i && sequential i) = true)
    (live : (runDecoded body s).status = .Running) :
    (runDecoded body s).pc = s.pc + BitVec.ofNat 64 (4 * body.length) := by
  induction body generalizing s with
  | nil => simp [runDecoded]
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at legal
    let next := Arm64.execInstWithSvc Arm64.noSyscalls i s
    change (runDecoded rest next).status = .Running at live
    change (runDecoded rest next).pc = _
    have alive : next.status = .Running := live_before rest next legal.2 live
    rw [ih next legal.2 live, linear_pc i legal.1.2 s alive]
    simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add]
    ac_rfl

private theorem phase_pc (lane : Fin 6) (s : Arm64.State) (live : (runDecoded (phase lane) s).status = .Running) :
    (runDecoded (phase lane) s).pc = s.pc + 128#64 := by
  have legal : (phase lane).all (fun i => localInstruction i && sequential i) = true := by
    fin_cases lane <;> decide +kernel
  exact linear_body _ _ legal live

private theorem table_unchanged (s : Arm64.State) (b : Boundary s) (n : Nat) :
    readWords (prefixMemory s n) (table s).base = modulusWords := by
  rw [← b.tableBytes]
  apply words_from_read
  intro i
  have reads :=
    read64_eq_of_cells (base := (table s).base + BitVec.ofNat 64 (8 * i.val)) (m := prefixMemory s n) (n := s.mem)
      (fun j => by
        let p := (table s).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
        have tableByte : (table s).Contains p := by
          change (table s).Contains ((table s).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          apply caller_region_contains_offset _ b.tableValid
          change 8 * i.val + j.val < 48
          have := i.isLt
          have := j.isLt
          omega
        exact prefix_frame s.mem (resultAddr s) (laneAnswer s) b.destination n p
          (fun mark => b.tableSeparate p ⟨mark, tableByte⟩))
  rw [reads]
  fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]

structure Through (s out : Arm64.State) (n : Nat) : Prop where
  mem : out.mem = prefixMemory s n
  pc : out.pc = s.pc + BitVec.ofNat 64 (128 * n)
  sp : out.sp = s.sp
  status : out.status = s.status
  dst : resultAddr out = resultAddr s
  left : leftAddr out = leftAddr s
  right : rightAddr out = rightAddr s
  link : out.readReg64 .lr = s.readReg64 .lr

private theorem next_phase (s mid : Arm64.State) (b : Boundary s) (lane : Fin 6)
    (initial : Through s mid lane.val) : Through s (runDecoded (phase lane) mid) (lane.val + 1) := by
  have pool : constantAddr lane mid = (table s).base := by
    unfold constantAddr table
    rw [initial.pc, BitVec.add_assoc]
    congr 1
    fin_cases lane <;> decide
  have inputLeft : readWords mid.mem (leftAddr mid + offset lane) =
      readWords s.mem (laneRegion (leftAddr s) lane).base := by
    rw [initial.left, initial.mem]
    exact read_later _ _ b.destination b.left b.aliasLeft lane lane.val (Nat.le_refl _)
  have inputRight : readWords mid.mem (rightAddr mid + offset lane) =
      readWords s.mem (laneRegion (rightAddr s) lane).base := by
    rw [initial.right, initial.mem]
    exact read_later _ _ b.destination b.right b.aliasRight lane lane.val (Nat.le_refl _)
  have ops : Operands lane mid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputLeft.symm ▸ b.leftCanonical lane, inputRight.symm ▸ b.rightCanonical lane⟩
    · change Reads mid.mem (leftAddr mid + offset lane)
      rw [initial.left, initial.mem]
      exact fun i => prefix_can_read _ _ _ _ _ _ (b.leftRead lane i)
    · change Reads mid.mem (rightAddr mid + offset lane)
      rw [initial.right, initial.mem]
      exact fun i => prefix_can_read _ _ _ _ _ _ (b.rightRead lane i)
    · rw [pool, initial.mem]
      exact fun i => prefix_can_read _ _ _ _ _ _ (b.tableRead i)
    · rw [pool, initial.mem]
      exact table_unchanged s b lane.val
    · change Writes mid.mem (resultAddr mid + offset lane)
      rw [initial.dst, initial.mem]
      exact fun i => prefix_can_write _ _ _ _ _ _ (b.resultWrite lane i)
  obtain ⟨memory, stack, status⟩ := phase_effect lane mid ops
  obtain ⟨dst, left, right, link⟩ := phase_registers lane mid
  refine ⟨?_, ?_, stack.trans initial.sp, status.trans initial.status, dst.trans initial.dst,
    left.trans initial.left, right.trans initial.right, link.trans initial.link⟩
  · rw [memory]
    change writeWords mid.mem (resultAddr mid + offset lane)
      (subtractResidues (readWords mid.mem (leftAddr mid + offset lane)) (readWords mid.mem (rightAddr mid + offset lane))) = _
    rw [inputLeft, inputRight, initial.mem, initial.dst]
    simp only [prefixMemory, writePrefix, dif_pos lane.isLt]
    try rfl
  · rw [phase_pc lane mid (status.trans (initial.status.trans b.live)), initial.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 18000 in
theorem run_prefix (s : Arm64.State) (b : Boundary s) (n : Nat) (bounds : n ≤ 6) :
    Through s (runDecoded (phasePrefix n) s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [phasePrefix, runDecoded], rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have fit : n < 6 := by omega
    simp only [phasePrefix, dif_pos fit, run_append]
    exact next_phase s _ b ⟨n, fit⟩ (ih (by omega))

def execute (s : Arm64.State) : Arm64.State := runDecoded code s

set_option maxRecDepth 18000 in
theorem native (s : Arm64.State) (b : Boundary s) :
    (execute s).mem = prefixMemory s 6 ∧ (execute s).pc = s.readReg64 .lr ∧
      (execute s).sp = s.sp ∧ (execute s).status = s.status := by
  have body := run_prefix s b 6 (by decide)
  rw [execute, code_shape, run_append]
  have retEffect (t : Arm64.State) :
      runDecoded [.ret .lr] t = {t with pc := t.readReg64 .lr} := by rfl
  rw [retEffect]
  exact ⟨body.mem, body.link, body.sp, body.status⟩

end Crypto.BlsFp6Sub.ARM64
