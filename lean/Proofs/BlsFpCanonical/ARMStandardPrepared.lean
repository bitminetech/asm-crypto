import Proofs.BlsFpCanonical.ARMStandardCall
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsFpCanonical.ARM64.StandardCall

open Arm64
open Crypto.BlsFpCanonical.Standard
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (enteredState frameMem read64_eq_of_cells writeWords writeWords_canRead writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

def called (s : State) : State := runDecoded [call] (entered s)

structure CallReady {base : Word} (c : Invocation base) : Prop where
  code : (called c.cpu).pc = multiplyBase base
  link : (called c.cpu).readReg64 .lr = base + 60#64
  stack : (called c.cpu).sp = locals c.cpu
  src : (called c.cpu).readReg64 .x0 = (inputRegion c.cpu).base
  dst : (called c.cpu).readReg64 .x2 = (outputRegion c.cpu).base
  data : (called c.cpu).readReg64 .x1 = locals c.cpu
  literal : readWords (called c.cpu).mem (locals c.cpu) = (⟨1, 0, 0, 0, 0, 0⟩ : Words)
  memory : (called c.cpu).mem = writeWords (frameMem c.cpu 96#64) (locals c.cpu) oneWord 6
  live : (called c.cpu).status = .Running

theorem branch_reg (s : State) (next link : Word) (r : BitVec 5) (different : r ≠ 30#5) :
    ((s.writeReg64 .lr link).setPC next).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have pc (a : State) : (a.setPC next).readReg64 (.gpr r) = a.readReg64 (.gpr r) := by cases a; rfl
  rw [pc, show Reg.lr = .gpr 30#5 from rfl, reg_write_gpr]
  by_cases zero : r = 31#5
  · simp [zero, State.readReg64]
  · simp (config := {decide := true}) [different, zero]

private theorem branch_mem (s : State) (next link : Word) :
    ((s.writeReg64 .lr link).setPC next).mem = s.mem := rfl

private theorem branch_stack (s : State) (next link : Word) :
    ((s.writeReg64 .lr link).setPC next).sp = s.sp := rfl

private theorem branch_status (s : State) (next link : Word) :
    ((s.writeReg64 .lr link).setPC next).status = s.status := rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem entered_mem (s : State) :
    (entered s).mem = writeWords (frameMem s 96#64) (locals s) oneWord 6 := by
  have place : argumentAddress (enteredState s 96#64) = locals s := (entered_result s).stack
  have preparedMem (u : State) :
      (prepared u).mem = writeWords u.mem (argumentAddress u) oneWord 6 := rfl
  have savedMem : (enteredState s 96#64).mem = frameMem s 96#64 := rfl
  unfold entered
  exact (preparedMem _).trans (congrArg₂ (fun m a => writeWords m a oneWord 6) savedMem place)

attribute [local irreducible] entered called

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem call_ready {base : Word} (c : Invocation base) : CallReady c := by
  let current := entered c.cpu
  have entry := entered_result c.cpu
  have atCall : current.pc = base + BitVec.ofNat 64 arm64CallOffset := by
    rw [show current.pc = _ from entry.pc, c.pc]
    rfl
  have jump : called c.cpu = (current.writeReg64 .lr (base + 60#64)).setPC (multiplyBase base) := by
    rw [called]
    exact call_effect base current atCall
  constructor
  all_goals rw [jump]
  · rfl
  · simp [State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · exact (branch_stack _ _ _).trans entry.stack
  · exact (branch_reg _ _ _ 0 (by decide)).trans entry.source
  · exact (branch_reg _ _ _ 2 (by decide)).trans entry.destination
  · exact (branch_reg _ _ _ 1 (by decide)).trans entry.multiplier
  · rw [branch_mem]
    exact entry.value
  · exact (branch_mem _ _ _).trans (entered_mem c.cpu)
  · exact (branch_status _ _ _).trans (entry.status.trans c.live)

theorem CallReady.canRead {base : Word} {c : Invocation base} (ready : CallReady c) {p : Word} {n : Nat}
    (allowed : c.cpu.mem.canRead p n = true) : (called c.cpu).mem.canRead p n = true := by
  rw [ready.memory, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ allowed)

theorem CallReady.canWrite {base : Word} {c : Invocation base} (ready : CallReady c) {p : Word} {n : Nat}
    (allowed : c.cpu.mem.canWrite p n = true) : (called c.cpu).mem.canWrite p n = true := by
  rw [ready.memory, frameMem]
  simpa only [Crypto.HMACSHA256.ARM64.writeWords_canWrite] using allowed

private theorem outside_slice {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬(stackRegion c.cpu).Contains p) (offset size : Nat)
    (fits : offset + size ≤ 176) (positive : 0 < size) :
    size ≤ (p - ((stackRegion c.cpu).base + BitVec.ofNat 64 offset)).toNat := by
  open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside) in
    exact caller_outside_delta (slice (stackRegion c.cpu) offset size)
      (slice_valid _ _ _ c.stackValid fits positive) p
      (fun contained => outside (slice_inside _ _ _ c.stackValid fits positive p contained))

theorem CallReady.frame {base : Word} {c : Invocation base} (ready : CallReady c) (p : Word)
    (outside : ¬(stackRegion c.cpu).Contains p) :
    (called c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have localAway := outside_slice c p outside 32 48 (by decide) (by decide)
  have savedAway := outside_slice c p outside 80 96 (by decide) (by decide)
  rw [← local_address] at localAway
  rw [← saved_address] at savedAway
  rw [ready.memory, writeWords_outside _ _ _ _ _ localAway, frameMem]
  exact writeWords_outside _ _ _ _ _ savedAway

theorem CallReady.readWord {base : Word} {c : Invocation base} (ready : CallReady c)
    (r : Region) (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) (off : Nat)
    (fits : off + 8 ≤ r.bytes) :
    (called c.cpu).mem.read64 (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  apply ready.frame
  intro touches
  apply apart _ ⟨touches, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by have := i.isLt; omega)

theorem CallReady.readBlock {base : Word} {c : Invocation base} (ready : CallReady c)
    (r : Region) (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) (fits : 48 ≤ r.bytes) :
    readWords (called c.cpu).mem r.base = readWords c.cpu.mem r.base := by
  have low := ready.readWord r valid apart 0 (by omega)
  have a := ready.readWord r valid apart 8 (by omega)
  have b := ready.readWord r valid apart 16 (by omega)
  have d := ready.readWord r valid apart 24 (by omega)
  have e := ready.readWord r valid apart 32 (by omega)
  have f := ready.readWord r valid apart 40 (by omega)
  unfold readWords
  simp only [BitVec.add_zero] at low
  change (called c.cpu).mem.read64 (r.base + (8 : Word)) = c.cpu.mem.read64 (r.base + (8 : Word)) at a
  change (called c.cpu).mem.read64 (r.base + (16 : Word)) = c.cpu.mem.read64 (r.base + (16 : Word)) at b
  change (called c.cpu).mem.read64 (r.base + (24 : Word)) = c.cpu.mem.read64 (r.base + (24 : Word)) at d
  change (called c.cpu).mem.read64 (r.base + (32 : Word)) = c.cpu.mem.read64 (r.base + (32 : Word)) at e
  change (called c.cpu).mem.read64 (r.base + (40 : Word)) = c.cpu.mem.read64 (r.base + (40 : Word)) at f
  rw [low, a, b, d, e, f]

end Crypto.BlsFpCanonical.ARM64.StandardCall
