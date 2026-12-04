import Proofs.KzgFrFromDigest.ARMCall

namespace Crypto.Kzg.FrFromDigest.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (enteredState frameMem read64_eq_of_cells writeWords writeWords_canRead writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def called (s : State) : State := runDecoded [call] (entered s)

structure CallReady {base : Word} (c : Invocation base) : Prop where
  code : (called c.cpu).pc = multiplyBase base
  link : (called c.cpu).readReg64 .lr = base + 80#64
  stack : (called c.cpu).sp = locals c.cpu
  src : (called c.cpu).readReg64 .x1 = locals c.cpu
  dst : (called c.cpu).readReg64 .x0 = (outputRegion c.cpu).base
  data : (called c.cpu).readReg64 .x2 = (radixRegion base).base
  literal : readLimbs (called c.cpu).mem (locals c.cpu) = (digestWords (frameMem c.cpu 96#64) (c.cpu.readReg64 .x1))
  memory : (called c.cpu).mem = writeWords (frameMem c.cpu 96#64) (locals c.cpu) (inputWord (digestWords (frameMem c.cpu 96#64) (c.cpu.readReg64 .x1))) 4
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
    (entered s).mem = writeWords (frameMem s 96#64) (locals s) (inputWord (digestWords (frameMem s 96#64) (s.readReg64 .x1))) 4 := by
  have place : argumentAddress (enteredState s 96#64) = locals s := (entered_result s).stack
  have preparedMem (u : State) :
      (prepared u).mem = writeWords u.mem (argumentAddress u) (inputWord (digestWords u.mem (u.readReg64 .x1))) 4 := rfl
  have savedMem : (enteredState s 96#64).mem = frameMem s 96#64 := rfl
  unfold entered
  have value : (enteredState s 96#64).readReg64 .x1 = s.readReg64 .x1 := by
    simp [enteredState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x1, Reg.x29, State.setMem, State.setPC]
  change (prepared (enteredState s 96#64)).mem = _
  rw [preparedMem]
  exact congrArg₂ (fun a v => writeWords (frameMem s 96#64) a (inputWord (digestWords (frameMem s 96#64) v)) 4)
    place value


attribute [local irreducible] entered called

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem call_ready {base : Word} (c : Invocation base) : CallReady c := by
  let current := entered c.cpu
  have entry := entered_result c.cpu
  have atCall : current.pc = base + BitVec.ofNat 64 arm64CallOffset := by
    rw [show current.pc = _ from entry.pc, c.pc]
    rfl
  have jump : called c.cpu = (current.writeReg64 .lr (base + 80#64)).setPC (multiplyBase base) := by
    rw [called]
    exact call_effect base current atCall
  constructor
  all_goals rw [jump]
  · rfl
  · simp [State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · exact (branch_stack _ _ _).trans entry.stack
  · exact (branch_reg _ _ _ 1 (by decide)).trans entry.source
  · exact (branch_reg _ _ _ 0 (by decide)).trans entry.destination
  · refine (branch_reg _ _ _ 2 (by decide)).trans (entry.multiplier.trans ?_)
    rw [c.pc]
    rfl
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

private theorem after_saved_region (s : State) (address : Word) (away : 128 ≤ (address - locals s).toNat) :
    96 ≤ (address - (s.sp - 96#64)).toNat := by
  have saved : s.sp - 96#64 = locals s + 32#64 := by
    simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [saved, ← address_reconstruct (locals s) address, bv_add_sub_add_left, BitVec.toNat_sub]
  have bound : (address - locals s).toNat < 2 ^ 64 := (address - locals s).isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem CallReady.frame {base : Word} {c : Invocation base} (ready : CallReady c) (p : Word)
    (outside : ¬(stackRegion c.cpu).Contains p) :
    (called c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have away : 128 ≤ (p - locals c.cpu).toNat := caller_outside_delta _ c.stackValid p outside
  rw [ready.memory, writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 32 ≤ 128) away), frameMem]
  exact writeWords_outside _ _ _ _ _ (after_saved_region _ _ away)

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
    (r : Region) (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) (fits : 32 ≤ r.bytes) :
    readLimbs (called c.cpu).mem r.base = readLimbs c.cpu.mem r.base := by
  have low := ready.readWord r valid apart 0 (by omega)
  have a := ready.readWord r valid apart 8 (by omega)
  have b := ready.readWord r valid apart 16 (by omega)
  have d := ready.readWord r valid apart 24 (by omega)
  unfold readLimbs
  simp only [BitVec.add_zero] at low
  rw [low, a, b, d]

private theorem frameWord {base : Word} {c : Invocation base} (off : Nat) (fits : off + 8 ≤ 32) :
    (frameMem c.cpu 96#64).read64 ((inputRegion c.cpu).base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 ((inputRegion c.cpu).base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  let address := (inputRegion c.cpu).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val
  have contains : (inputRegion c.cpu).Contains address := by
    dsimp only [address]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.inputValid _ (by change off + i.val < 32; have := i.isLt; omega)
  have outside : ¬ (stackRegion c.cpu).Contains address := fun found => c.stackInput _ ⟨found, contains⟩
  have away := caller_outside_delta _ c.stackValid address outside
  unfold frameMem
  apply writeWords_outside
  exact after_saved_region _ _ away

theorem digest_words_preserved {base : Word} (c : Invocation base) :
    digestWords (frameMem c.cpu 96#64) (c.cpu.readReg64 .x1) = digestWords c.cpu.mem (c.cpu.readReg64 .x1) := by
  have low := frameWord (c := c) 0 (by decide)
  simp only [BitVec.add_zero] at low
  simp only [digestWords, ← reverse_load_word]
  have location : (inputRegion c.cpu).base = c.cpu.readReg64 .x1 := rfl
  simp only [location] at low
  rw [low, ← location, frameWord 8 (by decide), frameWord 16 (by decide), frameWord 24 (by decide)]


end Crypto.Kzg.FrFromDigest.ARM64
