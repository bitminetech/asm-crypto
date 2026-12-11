import Proofs.KzgFrFromBytes.ARMDecision
import Proofs.KzgFrFromDigest.ARMPrepared

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.Kzg.FrFromDigest.ARM64 (locals inputWord store_pair)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Poly1305.ARM64 (run_append)

def stored (s : State) : State :=
  (s.setMem (writeWords s.mem s.sp (inputWord (numberRegs s)) 4)).setPC (s.pc + 8#64)

def setupState (s : State) : State :=
  ((((stored s).writeReg64 .x0 s.sp).writeReg64 .x1 (s.readReg64 .x15 + 72#64)).writeReg64 .x2
    (s.readReg64 .x19)).setPC (s.pc + 20#64)

private theorem move_sp (s : State) :
    runDecoded [.addSubImm .W64 .ADD .x0 .sp 0 false] s =
      (s.writeReg64 .x0 s.sp).setPC (s.pc + 4#64) := by
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, addWithCarry64_add]

private theorem add_radix (s : State) :
    runDecoded [.addSubImm .W64 .ADD .x1 .x15 72 false] s =
      (s.writeReg64 .x1 (s.readReg64 .x15 + 72#64)).setPC (s.pc + 4#64) := by
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, addWithCarry64_add]

theorem setup_effect (s : State) (align : s.spAligned = true)
    (write : ∀ i : Fin 4, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded validSetup s = setupState s := by
  let u := (s.setMem ((s.mem.write64 (s.sp + 0) (s.readReg64 .x9)).write64 (s.sp + 0 + 8)
    (s.readReg64 .x10))).setPC (s.pc + 4)
  have h0 : s.mem.canWrite (s.sp + 0#64) 8 = true := write 0
  have h1 : s.mem.canWrite (s.sp + 0#64 + 8#64) 8 = true := by simpa using write 1
  have h2 : u.mem.canWrite (u.sp + 16#64) 8 = true := by simpa [u, State.setMem, State.setPC] using write 2
  have h3 : u.mem.canWrite (u.sp + 16#64 + 8#64) 8 = true := by
    simpa [u, State.setMem, State.setPC, BitVec.add_assoc] using write 3
  have steps : validSetup = [.stp .W64 .x9 .x10 (.Offset .sp 0)] ++
      [.stp .W64 .x11 .x12 (.Offset .sp 16)] ++ [.addSubImm .W64 .ADD .x0 .sp 0 false] ++
      [.addSubImm .W64 .ADD .x1 .x15 72 false] ++ [.logicalShift .W64 .ORR .x2 .xzr .x19 .LSL 0] := rfl
  have pair0 := store_pair s .x9 .x10 0 align h0 h1
  have pair1 := store_pair u .x11 .x12 16 align h2 h3
  rw [steps, run_append, run_append, run_append, run_append, pair0]
  change runDecoded [_] (runDecoded [_] (runDecoded [_] (runDecoded [_] u))) = _
  rw [pair1, move_sp, add_radix, copied_reg]
  simp [setupState, stored, u, writeWords, inputWord, numberRegs, State.setPC, State.setMem, State.writeReg64,
    State.readReg64, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x15, Reg.x19, BitVec.add_assoc]

def prepared (s : State) := setupState (decided s)

theorem prepared_effect {base : Word} (c : Invocation base) : runDecoded validSetup (decided c.cpu) = prepared c.cpu := by
  apply setup_effect
  · unfold State.spAligned
    rw [decision_stack]
    simpa using c.localAligned
  · intro i
    rw [decision_memory, decision_stack, frameMem, writeWords_canWrite]
    exact c.entryGrants.localWrite i

theorem destination_reg (s : State) : (decided s).readReg64 .x19 = s.readReg64 .x1 := by
  rw [show Reg.x19 = .gpr 19#5 from rfl, decision_reg, ← show Reg.x19 = .gpr 19#5 from rfl]
  unfold located
  simpa [State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x19, Reg.x15, Reg.x2, Reg.x3, Reg.x4, Reg.x5] using prefix_reg s

theorem constants_reg (s : State) : (decided s).readReg64 .x15 = modulusAt s.pc := by
  rw [show Reg.x15 = .gpr 15#5 from rfl, decision_reg, ← show Reg.x15 = .gpr 15#5 from rfl]
  simp [located, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x15, Reg.x2, Reg.x3, Reg.x4, Reg.x5]

theorem number_at_decision {base : Word} (c : Invocation base) :
    numberRegs (decided c.cpu) = FrFromDigest.digestWords c.cpu.mem (c.cpu.readReg64 .x0) := by
  rw [← located_regs_number c]
  unfold numberRegs
  simp only [Reg.x9, Reg.x10, Reg.x11, Reg.x12, decision_reg]

def called (s : State) : State := runDecoded [call] (prepared s)

theorem call_effect (s : State) (base : Word) (atCall : s.pc = base + 112#64) :
    runDecoded [call] s = (s.writeReg64 .lr (base + 116#64)).setPC (multiplyBase base) := by
  simp [runDecoded, call, execInstWithSvc, State.setPC, atCall, multiplyBase, arm64FrMulDelta, arm64CallOffset,
    BitVec.add_assoc]

structure CallReady {base : Word} (c : Invocation base) : Prop where
  code : (called c.cpu).pc = multiplyBase base
  link : (called c.cpu).readReg64 .lr = base + 116#64
  stack : (called c.cpu).sp = locals c.cpu
  src : (called c.cpu).readReg64 .x0 = locals c.cpu
  dst : (called c.cpu).readReg64 .x2 = (outputRegion c.cpu).base
  data : (called c.cpu).readReg64 .x1 = (radixRegion base).base
  memory : (called c.cpu).mem = writeWords (frameMem c.cpu 96#64) (locals c.cpu)
    (inputWord (FrFromDigest.digestWords c.cpu.mem (c.cpu.readReg64 .x0))) 4
  live : (called c.cpu).status = .Running

attribute [local irreducible] decided

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem call_ready {base : Word} (c : Invocation base) (valid : c.valid) : CallReady c := by
  have chosen : (decided c.cpu).pc = base + 92#64 := by rw [decision_pc, if_pos valid]
  let s := decided c.cpu
  have pc : (prepared c.cpu).pc = base + 112#64 := by
    change s.pc + 20#64 = _
    rw [chosen, BitVec.add_assoc]; rfl
  have jump : called c.cpu = ((prepared c.cpu).writeReg64 .lr (base + 116#64)).setPC (multiplyBase base) :=
    call_effect _ _ pc
  have data : modulusAt c.cpu.pc + 72#64 = (radixRegion base).base := by
    unfold modulusAt radixRegion
    rw [c.pc, BitVec.add_assoc]; rfl
  constructor
  all_goals rw [jump]
  · rfl
  · simp [State.readReg64, State.setPC, State.writeReg64, RegFile.write, RegFile.read]
  · exact decision_stack c.cpu
  · change (((prepared c.cpu).writeReg64 .lr (base + 116#64)).setPC (multiplyBase base)).readReg64 (.gpr 0) = _
    rw [FrFromDigest.ARM64.branch_reg _ _ _ 0 (by decide)]
    change (prepared c.cpu).readReg64 .x0 = _
    simpa [prepared, setupState, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2] using decision_stack c.cpu
  · change (((prepared c.cpu).writeReg64 .lr (base + 116#64)).setPC (multiplyBase base)).readReg64 (.gpr 2) = _
    rw [FrFromDigest.ARM64.branch_reg _ _ _ 2 (by decide)]
    change (prepared c.cpu).readReg64 .x2 = _
    simpa [prepared, setupState, outputRegion, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2] using destination_reg c.cpu
  · change (((prepared c.cpu).writeReg64 .lr (base + 116#64)).setPC (multiplyBase base)).readReg64 (.gpr 1) = _
    rw [FrFromDigest.ARM64.branch_reg _ _ _ 1 (by decide)]
    change (prepared c.cpu).readReg64 .x1 = _
    calc
      (prepared c.cpu).readReg64 .x1 = (decided c.cpu).readReg64 .x15 + 72#64 := by
        simp [prepared, setupState, State.readReg64, State.writeReg64, State.setPC, RegFile.read,
          RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x15]
      _ = _ := by rw [constants_reg]; exact data
  · change (writeWords s.mem s.sp (inputWord (numberRegs s)) 4) = _
    rw [decision_memory, decision_stack, number_at_decision c]
  · exact (decision_status c.cpu).trans c.live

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


end Crypto.Kzg.FrFromBytes.ARM64
