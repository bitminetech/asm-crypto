import Proofs.BlsFpFromBytes.ARMStandardDecision
import Proofs.BlsFpCanonical.ARMPrepared

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64
open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpCanonical.ARM64 (locals branch_reg)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.Kzg.FrCanonical.ARM64 (store_pair)
open Crypto.Poly1305.ARM64 (run_append)

def stored (s : State) : State :=
  (s.setMem (writeWords s.mem s.sp (numberRegs s))).setPC (s.pc + 12#64)

def setupState (s : State) : State :=
  ((((stored s).writeReg64 .x0 s.sp).writeReg64 .x1 (s.readReg64 .x15 + 104#64)).writeReg64 .x2
    (s.readReg64 .x19)).setPC (s.pc + 24#64)

private theorem move_sp (s : State) :
    runDecoded [.addSubImm .W64 .ADD .x0 .sp 0 false] s =
      (s.writeReg64 .x0 s.sp).setPC (s.pc + 4#64) := by
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, addWithCarry64_add]

private theorem add_radix (s : State) :
    runDecoded [.addSubImm .W64 .ADD .x1 .x15 104 false] s =
      (s.writeReg64 .x1 (s.readReg64 .x15 + 104#64)).setPC (s.pc + 4#64) := by
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, addWithCarry64_add]

theorem setup_effect (s : State) (align : s.spAligned = true)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded validSetup s = setupState s := by
  let first := (s.setMem ((s.mem.write64 (s.sp + 0#64) (s.readReg64 .x9)).write64
    (s.sp + 0#64 + 8#64) (s.readReg64 .x10))).setPC (s.pc + 4#64)
  let second := (first.setMem ((first.mem.write64 (first.sp + 16#64) (first.readReg64 .x11)).write64
    (first.sp + 16#64 + 8#64) (first.readReg64 .x12))).setPC (first.pc + 4#64)
  have h0 : s.mem.canWrite (s.sp + 0#64) 8 = true := write 0
  have h1 : s.mem.canWrite (s.sp + 0#64 + 8#64) 8 = true := by simpa using write 1
  have h2 : first.mem.canWrite (first.sp + 16#64) 8 = true := by simpa [first, State.setMem, State.setPC] using write 2
  have h3 : first.mem.canWrite (first.sp + 16#64 + 8#64) 8 = true := by
    simpa [first, State.setMem, State.setPC, BitVec.add_assoc] using write 3
  have h4 : second.mem.canWrite (second.sp + 32#64) 8 = true := by
    simpa [first, second, State.setMem, State.setPC] using write 4
  have h5 : second.mem.canWrite (second.sp + 32#64 + 8#64) 8 = true := by
    simpa [first, second, State.setMem, State.setPC, BitVec.add_assoc] using write 5
  have steps : validSetup = [.stp .W64 .x9 .x10 (.Offset .sp 0)] ++ [.stp .W64 .x11 .x12 (.Offset .sp 16)] ++
      [.stp .W64 .x13 .x14 (.Offset .sp 32)] ++ [.addSubImm .W64 .ADD .x0 .sp 0 false] ++
      [.addSubImm .W64 .ADD .x1 .x15 104 false] ++ [.logicalShift .W64 .ORR .x2 .xzr .x19 .LSL 0] := rfl
  have pair0 := store_pair s .x9 .x10 0 align h0 h1
  have pair1 := store_pair first .x11 .x12 16 align h2 h3
  have pair2 := store_pair second .x13 .x14 32 align h4 h5
  rw [steps, run_append, run_append, run_append, run_append, run_append, pair0]
  change runDecoded [_] (runDecoded [_] (runDecoded [_] (runDecoded [_] (runDecoded [_] first)))) = _
  rw [pair1]
  change runDecoded [_] (runDecoded [_] (runDecoded [_] (runDecoded [_] second))) = _
  rw [pair2, move_sp, add_radix, copied_reg]
  simp [setupState, stored, first, second, writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord,
    numberRegs, State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
    Reg.x0, Reg.x1, Reg.x2, Reg.x15, Reg.x19, BitVec.add_assoc]

def prepared (s : State) := setupState (decided s)

private theorem setup_status (s : State) : (setupState s).status = s.status := rfl

theorem prepared_status (s : State) : (prepared s).status = (decided s).status :=
  setup_status (decided s)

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
  exact located_destination s

theorem constants_reg (s : State) : (decided s).readReg64 .x15 = modulusAt s.pc := by
  rw [show Reg.x15 = .gpr 15#5 from rfl, decision_reg, ← show Reg.x15 = .gpr 15#5 from rfl]
  exact located_constants s

theorem number_at_decision {base : Word} (c : Invocation base) :
    numberRegs (decided c.cpu) = reverseWords (readWords c.cpu.mem (inputRegion c.cpu).base) := by
  rw [← located_regs_number c]
  unfold numberRegs
  simp only [Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, decision_reg]

def called (s : State) := runDecoded [call] (prepared s)

theorem call_effect (s : State) (base : Word) (atCall : s.pc = base + 140#64) :
    runDecoded [call] s = (s.writeReg64 .lr (base + 144#64)).setPC (multiplyBase base) := by
  simp [runDecoded, call, execInstWithSvc, State.setPC, atCall, multiplyBase, arm64MulDelta, arm64CallOffset,
    BitVec.add_assoc]

structure CallReady {base : Word} (c : Invocation base) : Prop where
  code : (called c.cpu).pc = multiplyBase base
  link : (called c.cpu).readReg64 .lr = base + 144#64
  stack : (called c.cpu).sp = locals c.cpu
  src : (called c.cpu).readReg64 .x0 = locals c.cpu
  dst : (called c.cpu).readReg64 .x2 = (outputRegion c.cpu).base
  data : (called c.cpu).readReg64 .x1 = (radixRegion base).base
  memory : (called c.cpu).mem = writeWords (frameMem c.cpu 96#64) (locals c.cpu)
    (reverseWords (readWords c.cpu.mem (inputRegion c.cpu).base))
  live : (called c.cpu).status = .Running

attribute [local irreducible] decided

private structure PreparedCall (s t : State) (base : Word) : Prop where
  code : t.pc = multiplyBase base
  link : t.readReg64 .lr = base + 144#64
  stack : t.sp = s.sp
  src : t.readReg64 .x0 = s.sp
  dst : t.readReg64 .x2 = s.readReg64 .x19
  data : t.readReg64 .x1 = s.readReg64 .x15 + 104#64
  memory : t.mem = writeWords s.mem s.sp (numberRegs s)
  live : t.status = s.status

private theorem ready_from (s : State) (base : Word) (chosen : s.pc = base + 116#64) :
    PreparedCall s (runDecoded [call] (setupState s)) base := by
  have pc : (setupState s).pc = base + 140#64 := by
    change s.pc + 24#64 = _
    rw [chosen, BitVec.add_assoc]
    rfl
  rw [call_effect _ _ pc]
  constructor
  · rfl
  · simp [State.readReg64, State.setPC, State.writeReg64, RegFile.write, RegFile.read]
  · rfl
  · change (((setupState s).writeReg64 .lr (base + 144#64)).setPC (multiplyBase base)).readReg64 (.gpr 0) = _
    rw [branch_reg _ _ _ 0 (by decide)]
    change (setupState s).readReg64 .x0 = _
    simp [setupState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x0, Reg.x1, Reg.x2]
  · change (((setupState s).writeReg64 .lr (base + 144#64)).setPC (multiplyBase base)).readReg64 (.gpr 2) = _
    rw [branch_reg _ _ _ 2 (by decide)]
    change (setupState s).readReg64 .x2 = _
    simp [setupState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x0, Reg.x1, Reg.x0, Reg.x1, Reg.x2]
  · change (((setupState s).writeReg64 .lr (base + 144#64)).setPC (multiplyBase base)).readReg64 (.gpr 1) = _
    rw [branch_reg _ _ _ 1 (by decide)]
    change (setupState s).readReg64 .x1 = _
    simp [setupState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2]
  · rfl
  · rfl

theorem call_ready {base : Word} (c : Invocation base) (valid : c.valid) : CallReady c := by
  have chosen : (decided c.cpu).pc = base + 116#64 := by rw [decision_pc, if_pos valid]
  have ready : PreparedCall (decided c.cpu) (called c.cpu) base := ready_from _ _ chosen
  have data : modulusAt c.cpu.pc + 104#64 = (radixRegion base).base := by
    unfold modulusAt radixRegion
    rw [c.pc, BitVec.add_assoc]
    rfl
  refine ⟨ready.code, ready.link, ready.stack.trans (decision_stack c.cpu), ready.src.trans (decision_stack c.cpu),
    ready.dst.trans (destination_reg c.cpu), ready.data.trans ((congrArg (· + 104#64) (constants_reg c.cpu)).trans data),
    ?_, ready.live.trans ((decision_status c.cpu).trans c.live)⟩
  rw [ready.memory, decision_memory, decision_stack, number_at_decision c]

theorem CallReady.canRead {base : Word} {c : Invocation base} (ready : CallReady c) {p : Word} {n : Nat}
    (allowed : c.cpu.mem.canRead p n = true) : (called c.cpu).mem.canRead p n = true := by
  rw [ready.memory, writeWords, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ allowed)

theorem CallReady.canWrite {base : Word} {c : Invocation base} (ready : CallReady c) {p : Word} {n : Nat}
    (allowed : c.cpu.mem.canWrite p n = true) : (called c.cpu).mem.canWrite p n = true := by
  rw [ready.memory, writeWords, frameMem]
  simpa only [writeWords_canWrite] using allowed

end Crypto.BlsFpFromBytes.StandardARM64
