import Proofs.KzgInterpolate.ARMCode
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Crypto.Kzg.Interpolate.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Kzg.FrFromU64.ARM64 (branch_reg)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)

def localStack (s : State) : Word := s.sp - 96#64

def readyRoots (s : State) : State :=
  let entered := enteredState s 96
  (((((entered.writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x21 (s.readReg64 .x1)).writeReg64
    .x20 (s.readReg64 .x2)).writeReg64 .x1 (s.readReg64 .x2)).writeReg64
    .x0 (inputAddress s.pc arm64RootsOrderDelta)).setPC (s.pc + 48#64)

def readyFft (s : State) : State :=
  ((((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
    (inputAddress (s.pc - 68#64) arm64ReversalOrderDelta)).writeReg64
    .x2 (s.readReg64 .x20)).writeReg64 .x3
    (inputAddress (s.pc - 68#64) arm64InverseDelta)).setPC (s.pc + 16#64)

def readyReversal (s : State) : State :=
  (((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
    (inputAddress (s.pc - 52#64) arm64ReversalOrderDelta)).writeReg64
    .x2 (inputAddress (s.pc - 52#64) arm64ReversalStrideDelta)).setPC (s.pc + 12#64)

private theorem address_eq (base : Word) (d : Int) : inputAddress base d = base + BitVec.ofInt 64 d := BitVec.add_comm _ _

private theorem set_fft_registers (s : State) (d f : Word) :
    runDecoded [mov .x0 .x19, .adr false .x1 d, mov .x2 .x20, .adr false .x3 f] s =
      ((((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
        (s.pc + (4#64 + d))).writeReg64 .x2 (s.readReg64 .x20)).writeReg64 .x3
        (s.pc + (12#64 + f))).setPC (s.pc + 16#64) := by
  simp [runDecoded, mov, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x19, Reg.x20, Reg.xzr,
    BitVec.add_assoc]
  all_goals rw [← BitVec.add_assoc 4#64, ← BitVec.add_assoc 4#64] <;> rfl

theorem prepare_fft_effect (s : State) : runDecoded prepareFft s = readyFft s := by
  have order : s.pc + (4#64 + BitVec.ofInt 64 (arm64ReversalOrderDelta - ((72 : Nat) : Int))) =
      inputAddress (s.pc - 68#64) arm64ReversalOrderDelta := by
    rw [address_eq, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have flag : s.pc + (12#64 + BitVec.ofInt 64 (arm64InverseDelta - ((80 : Nat) : Int))) =
      inputAddress (s.pc - 68#64) arm64InverseDelta := by
    rw [address_eq, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  unfold prepareFft inputPointer
  rw [set_fft_registers,order,flag]
  rfl

theorem ready_table (s : State) : (readyRoots s).readReg64 .x20 = s.readReg64 .x2 := by
  rfl

theorem ready_roots_registers (s : State) :
    (readyRoots s).sp = localStack s ∧ (readyRoots s).readReg64 .x0 = inputAddress s.pc arm64RootsOrderDelta ∧
    (readyRoots s).readReg64 .x1 = s.readReg64 .x2 ∧ (readyRoots s).readReg64 .x19 = s.readReg64 .x0 ∧
    (readyRoots s).status = s.status ∧ (readyRoots s).mem = frameMem s 96 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ready_reversal_registers (s : State) :
    (readyReversal s).sp = s.sp ∧ (readyReversal s).readReg64 .x0 = s.readReg64 .x19 ∧
    (readyReversal s).readReg64 .x1 = inputAddress (s.pc - 52#64) arm64ReversalOrderDelta ∧
    (readyReversal s).readReg64 .x2 = inputAddress (s.pc - 52#64) arm64ReversalStrideDelta ∧
    (readyReversal s).status = s.status ∧ (readyReversal s).mem = s.mem := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 9000 in
theorem prepare_roots_effect (s : State) (save : SaveGrants s) :
    runDecoded prepareRoots s = readyRoots s := by
  rw [prepareRoots, run_append, enter_code s 96 save.aligned save.saveAligned save.writes]
  unfold readyRoots
  simp [runDecoded, execute, mov, inputPointer, address_eq, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setMem,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x21, Reg.x2, Reg.x20, Reg.x29, Reg.x19, Reg.x0, Reg.x1, Reg.xzr,
    enteredState, BitVec.add_assoc]
  all_goals rfl

set_option maxRecDepth 9000 in
theorem prepare_reversal_effect (s : State) : runDecoded prepareReversal s = readyReversal s := by
  simp [prepareReversal, readyReversal, runDecoded, execute, mov, inputPointer, address_eq, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x19, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

theorem roots_edge {base : Word} {s : State} (pc : s.pc = base + 48#64) :
    execute rootsCall s = (s.writeReg64 .lr (base + 52#64)).setPC (rootsBase base) := by
  rw [rootsCall, call_state, pc, rootsBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem reversal_edge {base : Word} {s : State} (pc : s.pc = base + 64#64) :
    execute reversalCall s = (s.writeReg64 .lr (base + 68#64)).setPC (reversalBase base) := by
  rw [reversalCall, call_state, pc, reversalBase, BitVec.add_comm (BitVec.ofInt 64 arm64ReversalDelta) base, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem fft_edge {base : Word} {s : State} (pc : s.pc = base + 84#64) :
    execute fftCall s = (s.writeReg64 .lr (base + 88#64)).setPC (fftBase base) := by
  rw [fftCall, call_state, pc, fftBase, BitVec.add_comm (BitVec.ofInt 64 arm64FftDelta) base, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem wrapper_roots {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) (save : SaveGrants s) :
    ∃ events, events.length = 12 ∧ LinkedExecution (imageAt base) s events (readyRoots s) ∧
      events = decodedEvents prepareRoots s := by
  have start : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  have ready : (runDecoded prepareRoots s).status = .Running := by
    rw [prepare_roots_effect s save]
    exact (ready_roots_registers s).2.2.2.2.1.trans live
  obtain ⟨events, path⟩ := fragment_replay fragments.1 start loaded ready
  have observations := path.decoded_events
  rw [prepare_roots_effect s save] at path
  exact ⟨events, path.event_count.trans rfl,
    replay_linked (imageAt := imageAt base) (routine := Code.wrapper) path (checkStraightLine_permitted fragments.1), observations⟩

theorem wrapper_reversal {base : Word} {s : State} (pc : s.pc = base + 52#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 3 ∧ LinkedExecution (imageAt base) s events (readyReversal s) ∧
      events = decodedEvents prepareReversal s := by
  have ready : (runDecoded prepareReversal s).status = .Running := by
    rw [prepare_reversal_effect]
    exact (ready_reversal_registers s).2.2.2.2.1.trans live
  obtain ⟨events, path⟩ := fragment_replay fragments.2.2.1 pc loaded ready
  have observations := path.decoded_events
  rw [prepare_reversal_effect] at path
  exact ⟨events, path.event_count.trans rfl,
    replay_linked (imageAt := imageAt base) (routine := Code.wrapper) path (checkStraightLine_permitted fragments.2.2.1), observations⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem wrapper_fft {base : Word} {s : State} (pc : s.pc = base + 68#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 4 ∧ LinkedExecution (imageAt base) s events (readyFft s) ∧
      events = decodedEvents prepareFft s := by
  have ready : (runDecoded prepareFft s).status = .Running := by
    rw [prepare_fft_effect]
    exact live
  obtain ⟨events, path⟩ := fragment_replay fragments.2.2.2.2.1 pc loaded ready
  have observations := path.decoded_events
  rw [prepare_fft_effect] at path
  exact ⟨events, path.event_count.trans rfl,
    replay_linked (imageAt := imageAt base) (routine := Code.wrapper) path (checkStraightLine_permitted fragments.2.2.2.2.1), observations⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem call_path {base : Word} {s : State} {site : Nat} {distance : Word}
    (pc : s.pc = base + BitVec.ofNat 64 site) (fits : site < 2 ^ 64)
    (slot : decodeAt image site = some (.bl distance)) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation (.bl distance) s] (execute (.bl distance) s) := by
  have relative : (s.pc - base).toNat = site := by rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have address : (imageAt base Code.wrapper).fetch s.pc = some (.bl distance) :=
    Crypto.Kzg.FrPow.ARM64.declared_instruction arm64Instructions base s.pc site (.bl distance) relative slot
  exact .step (imageAt := imageAt base) (routine := Code.wrapper) (.call _) live address
    (loaded_fetch_of_fetch loaded address) (.nil _ live)

set_option maxHeartbeats 1800000 in
theorem roots_path {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) (save : SaveGrants s) :
    ∃ events, events.length = 13 ∧
      LinkedExecution (imageAt base) s events
        (((readyRoots s).writeReg64 .lr (base + 52#64)).setPC (rootsBase base)) ∧
      events = decodedEvents prepareRoots s ++ [instructionObservation rootsCall (readyRoots s)] := by
  obtain ⟨events, count, first, observations⟩ := wrapper_roots pc loaded live save
  have site : (readyRoots s).pc = base + BitVec.ofNat 64 arm64RootsCall := by
    change s.pc + 48#64 = _
    rw [pc]
    rfl
  have ready : (readyRoots s).status = .Running := (ready_roots_registers s).2.2.2.2.1.trans live
  have tail := call_path site (by decide) fragments.2.1 (first.keeps_code loaded) ready
  change LinkedExecution (imageAt base) (readyRoots s) [instructionObservation rootsCall (readyRoots s)]
    (execute rootsCall (readyRoots s)) at tail
  rw [roots_edge site] at tail
  exact ⟨_, by simp [count], first.append tail, congrArg (· ++ [_]) observations⟩

set_option maxHeartbeats 1800000 in
theorem reversal_path {base : Word} {s : State} (pc : s.pc = base + 52#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 4 ∧
      LinkedExecution (imageAt base) s events
        (((readyReversal s).writeReg64 .lr (base + 68#64)).setPC (reversalBase base)) ∧
      events = decodedEvents prepareReversal s ++ [instructionObservation reversalCall (readyReversal s)] := by
  obtain ⟨events, count, first, observations⟩ := wrapper_reversal pc loaded live
  have site : (readyReversal s).pc = base + BitVec.ofNat 64 arm64ReversalCall := by
    change s.pc + 12#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ready : (readyReversal s).status = .Running := (ready_reversal_registers s).2.2.2.2.1.trans live
  have tail := call_path site (by decide) fragments.2.2.2.1 (first.keeps_code loaded) ready
  change LinkedExecution (imageAt base) (readyReversal s) [instructionObservation reversalCall (readyReversal s)]
    (execute reversalCall (readyReversal s)) at tail
  rw [reversal_edge site] at tail
  exact ⟨_, by simp [count], first.append tail, congrArg (· ++ [_]) observations⟩

theorem fft_path {base : Word} {s : State} (pc : s.pc = base + 68#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 5 ∧
      LinkedExecution (imageAt base) s events
        (((readyFft s).writeReg64 .lr (base + 88#64)).setPC (fftBase base)) ∧
      events = decodedEvents prepareFft s ++ [instructionObservation fftCall (readyFft s)] := by
  obtain ⟨events, count, first, observations⟩ := wrapper_fft pc loaded live
  have site : (readyFft s).pc = base + BitVec.ofNat 64 arm64FftCall := by
    change s.pc + 16#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ready : (readyFft s).status = .Running := live
  have tail := call_path site (by decide) fragments.2.2.2.2.2.1 (first.keeps_code loaded) ready
  change LinkedExecution (imageAt base) (readyFft s) [instructionObservation fftCall (readyFft s)]
    (execute fftCall (readyFft s)) at tail
  rw [fft_edge site] at tail
  exact ⟨_, by simp [count], first.append tail, congrArg (· ++ [_]) observations⟩

end Crypto.Kzg.Interpolate.ARM64
