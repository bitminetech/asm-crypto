import Proofs.AES128CTR.ARM64WrapperExecution
import Proofs.AES128CTR.ARM64ExpandReplay
import Proofs.AES128CTR.ARM64CtrXorReplay
import Proofs.AES128CTR.ARM64CapacityTrace

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses read8_of_cell runDecoded)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords_outside decodedEvents decodedEvents_length decodedEvents_append read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (call_state callerLeave checkStraightLine checkStraightLine_permitted routineImage run_append
  stepEvents nextEvent leave_caller)
open Crypto.Reference (AES128Key)

def wrapperExpandArguments : List Arm64.Instr := expandCallCode.take 2
def wrapperXorArguments : List Arm64.Instr := ctrHelperCallCode.take 7
def wrapperReturnCode : List Arm64.Instr := ctrSuccessStatus :: callerLeave ctrLocals

set_option maxRecDepth 8192 in
theorem wrapper_replay_bound :
    checkStraightLine (routineImage ctrInstructions) 0x4c wrapperExpandArguments = true ∧
    CtrRoutine.wrapper.decode 0x54 = some (.bl 0x39c#64) ∧
    BitVec.ofNat 64 CtrRoutine.wrapper.offset + (0x54#64 + 0x39c#64) = BitVec.ofNat 64 CtrRoutine.expand.offset ∧
    checkStraightLine (routineImage ctrInstructions) 0x58 ctrHeaderCode = true ∧
    checkStraightLine (routineImage ctrInstructions) 0x64 wrapperXorArguments = true ∧
    CtrRoutine.wrapper.decode 0x80 = some (.bl 0x470#64) ∧
    BitVec.ofNat 64 CtrRoutine.wrapper.offset + (0x80#64 + 0x470#64) = BitVec.ofNat 64 CtrRoutine.xor.offset ∧
    checkStraightLine (routineImage ctrInstructions) 0x84 wrapperReturnCode = true := by
  decide +kernel

private theorem wrapper_expand_code : wrapperExpandArguments ++ [.bl 0x39c#64] = expandCallCode := rfl
private theorem wrapper_xor_code : wrapperXorArguments ++ [.bl 0x470#64] = ctrHelperCallCode := rfl

private theorem wrapper_return_decoded (s : Arm64.State) :
    runDecoded wrapperReturnCode (wrapperCipher s) = executeCtrSuccess s := by
  unfold executeCtrSuccess wrapperExit
  rw [show wrapperReturnCode = [ctrSuccessStatus] ++ callerLeave ctrLocals from rfl, run_append]

private theorem prepared_pc_status (ops : List Arm64.Instr) (d : BitVec 64) (s : Arm64.State) :
    let ready := runDecoded ops s
    let called := runDecoded (ops ++ [.bl d]) s
    called.pc = ready.pc + d ∧ called.status = ready.status := by
  rw [run_append]
  change (execute (.bl d) (runDecoded ops s)).pc = _ ∧ (execute (.bl d) (runDecoded ops s)).status = _
  rw [call_state]
  exact ⟨rfl, rfl⟩

attribute [local irreducible] runDecoded ctrCapacityBranch wrapperExpandSite wrapperExpanded wrapperHeader
  wrapperXorSite wrapperCipher executeCtrSuccess

def wrapperCapacityEvents (s : Arm64.State) :=
  decodedEvents (capacityPath (decide ((outputCapacity s).toNat < 24))) s

theorem wrapper_capacity_observed (base : BitVec 64) (s : Arm64.State) (a : RejectionAccess s)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running) (code : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (wrapperCapacityEvents s) (ctrCapacityBranch s) := by
  obtain ⟨events, guard⟩ := capacity_replay (CtrRoutine.wrapper.address base) s a pc live (code .wrapper)
  have entry := CtrNativeRun.of_replay (routine := .wrapper) guard (capacity_path_permitted _)
  rw [guard.decoded_events] at entry
  exact entry

def wrapperExpandCallEvents (s : Arm64.State) := preparedCallEvents wrapperExpandArguments 0x39c#64 (ctrCapacityBranch s)
def wrapperExpandEvents (s : Arm64.State) := wrapperExpandCallEvents s ++ expandEvents (wrapperExpandSite s)

def wrapperXorCallEvents (s : Arm64.State) := preparedCallEvents wrapperXorArguments 0x470#64 (wrapperHeader s)
private def wrapperCipherEvents (s : Arm64.State) :=
  (decodedEvents ctrHeaderCode (wrapperExpanded s) ++ wrapperXorCallEvents s) ++ ctrXorEvents (wrapperXorSite s)

def wrapperSuccessEvents (s : Arm64.State) : List InstructionObservation :=
  ((wrapperCapacityEvents s ++ wrapperExpandEvents s) ++ wrapperCipherEvents s) ++
    decodedEvents wrapperReturnCode (wrapperCipher s)

theorem wrapper_expand_start (base : BitVec 64) (s : Arm64.State)
    (entry : RejectionAccess s) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base (ctrCapacityBranch s).mem) :
    CtrNativeRun base (ctrCapacityBranch s) (wrapperExpandCallEvents s) (wrapperExpandSite s) ∧
      (wrapperExpandSite s).pc = CtrRoutine.expand.address base ∧
      (wrapperExpandSite s).readReg64 .lr = CtrRoutine.wrapper.address base + 0x58#64 := by
  let guard := ctrCapacityBranch s
  let called := wrapperExpandSite s
  obtain ⟨source, _, _, _, _, guardPC, _, guardMem, guardStatus⟩ := ctr_accepted_entry_effect s entry room
  obtain ⟨arg, _, callPC, _, callMem, _, callStatus⟩ := expand_call_effect guard
  have origin : guard.pc = CtrRoutine.wrapper.address base + 0x4c#64 := guardPC.trans (congrArg (· + 0x4c#64) pc)
  obtain ⟨preparedPC, preparedStatus⟩ := prepared_pc_status wrapperExpandArguments 0x39c#64 guard
  rw [wrapper_expand_code, callPC, origin, BitVec.add_assoc] at preparedPC
  have atCall : (runDecoded wrapperExpandArguments guard).pc = CtrRoutine.wrapper.address base + 0x54#64 := by
    apply (BitVec.add_left_inj 0x39c#64).mp
    rw [BitVec.add_assoc]
    exact preparedPC.symm
  have running : (runDecoded wrapperExpandArguments guard).status = .Running := by
    rw [← preparedStatus, wrapper_expand_code, callStatus]
    exact guardStatus.trans live
  obtain ⟨link, start, returnPC⟩ := native_observed_call (caller := .wrapper) (callee := .expand)
    wrapper_replay_bound.1 origin atCall loaded running (by decide) wrapper_replay_bound.2.1 wrapper_replay_bound.2.2.1
  rw [wrapper_expand_code, ← wrapperExpandSite] at link start returnPC
  exact ⟨link, start, returnPC⟩

theorem wrapper_expand_bytes (s : Arm64.State) (key : AES128Key) (entry : RejectionAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyOutsideSave : ∀ i : Fin 16, 96 ≤ (atByte (s.readReg64 .x0) i.val - savedFrame s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    ∀ i : Fin 16, (wrapperExpandSite s).mem.read8 (atByte ((wrapperExpandSite s).readReg64 .x0) i.val) = key[i].toBitVec := by
  obtain ⟨source, _, _, _, _, _, _, guardMem, _⟩ := ctr_accepted_entry_effect s entry room
  obtain ⟨arg, _, _, _, callMem, _, _⟩ := expand_call_effect (ctrCapacityBranch s)
  intro i
  rw [wrapperExpandSite, callMem, guardMem, arg, source, ← keyBytes i]
  exact read8_of_cell _ (writeWords_outside _ _ _ _ _ (keyOutsideSave i))

theorem wrapper_expand_observed (base : BitVec 64) (s : Arm64.State) (key : AES128Key)
    (access : WrapperCallAccess s) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base (ctrCapacityBranch s).mem) :
    CtrNativeRun base (ctrCapacityBranch s) (wrapperExpandEvents s) (wrapperExpanded s) ∧
      (wrapperExpanded s).pc = CtrRoutine.wrapper.address base + 0x58#64 := by
  obtain ⟨link, start, returnPC⟩ := wrapper_expand_start base s access.entry room pc live loaded
  have encoded := wrapper_expand_bytes s key access.entry room access.keyOutsideSave keyBytes
  have body := expand_call_native_observed base _ key access.expand encoded start link.done_running (link.keeps_code loaded)
  obtain ⟨_, exitPC, _, _, _, _⟩ := expand_call_ref (wrapperExpandSite s) key access.expand encoded
  rw [wrapperExpanded]
  exact ⟨link.append body, exitPC.trans returnPC⟩

theorem wrapper_xor_start (base : BitVec 64) (s : Arm64.State)
    (offsetWrite : (wrapperExpanded s).mem.canWrite (headerBase (wrapperExpanded s)) 8 = true)
    (countWrite : (wrapperExpanded s).mem.canWrite (headerBase (wrapperExpanded s) + 8#64) 8 = true)
    (sourceRead : (wrapperHeader s).mem.canRead (sourceOffsetAddr (wrapperHeader s)) 8 = true)
    (pc : (wrapperExpanded s).pc = CtrRoutine.wrapper.address base + 0x58#64)
    (live : (wrapperExpanded s).status = .Running) (loaded : CtrCodeLoaded base (wrapperExpanded s).mem) :
    CtrNativeRun base (wrapperExpanded s) (decodedEvents ctrHeaderCode (wrapperExpanded s) ++ wrapperXorCallEvents s) (wrapperXorSite s) ∧
      (wrapperXorSite s).pc = CtrRoutine.xor.address base ∧
      (wrapperXorSite s).readReg64 .lr = CtrRoutine.wrapper.address base + 0x84#64 := by
  let expanded := wrapperExpanded s
  let headers := wrapperHeader s
  let called := wrapperXorSite s
  obtain ⟨_, _, headerStatus, headerPC, _, _, _, _⟩ :=
    ctr_header_effect expanded offsetWrite countWrite
  have headerLive := headerStatus.trans live
  have wrote := native_observed_fragment (routine := .wrapper) wrapper_replay_bound.2.2.2.1 pc loaded headerLive
  have origin : headers.pc = CtrRoutine.wrapper.address base + 0x64#64 := by
    unfold headers wrapperHeader
    rw [headerPC, pc, BitVec.add_assoc]
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, callStatus, callPC, _⟩ := ctr_helper_call_effect headers sourceRead
  obtain ⟨preparedPC, preparedStatus⟩ := prepared_pc_status wrapperXorArguments 0x470#64 headers
  rw [wrapper_xor_code, callPC, origin, BitVec.add_assoc] at preparedPC
  have atCall : (runDecoded wrapperXorArguments headers).pc = CtrRoutine.wrapper.address base + 0x80#64 := by
    apply (BitVec.add_left_inj 0x470#64).mp
    rw [BitVec.add_assoc]
    exact preparedPC.symm
  have running : (runDecoded wrapperXorArguments headers).status = .Running := by
    rw [← preparedStatus, wrapper_xor_code, callStatus]
    unfold headers wrapperHeader
    exact headerLive
  have wroteHeaders : CtrNativeRun base expanded (decodedEvents ctrHeaderCode expanded) headers := by
    unfold headers wrapperHeader
    exact wrote
  obtain ⟨link, start, returnPC⟩ := native_observed_call (caller := .wrapper) (callee := .xor)
    wrapper_replay_bound.2.2.2.2.1 origin atCall (wroteHeaders.keeps_code loaded) running
    (by decide) wrapper_replay_bound.2.2.2.2.2.1 wrapper_replay_bound.2.2.2.2.2.2.1
  rw [wrapper_xor_code, ← wrapperXorSite] at link start returnPC
  exact ⟨wroteHeaders.append link, start, returnPC⟩

private theorem wrapper_xor_observed (base : BitVec 64) (s : Arm64.State) (access : WrapperSuccessAccess s)
    (pc : (wrapperExpanded s).pc = CtrRoutine.wrapper.address base + 0x58#64)
    (live : (wrapperExpanded s).status = .Running) (loaded : CtrCodeLoaded base (wrapperExpanded s).mem) :
    CtrNativeRun base (wrapperExpanded s) (wrapperCipherEvents s) (wrapperCipher s) ∧
      (wrapperCipher s).pc = CtrRoutine.wrapper.address base + 0x84#64 := by
  obtain ⟨path, start, returnPC⟩ := wrapper_xor_start base s access.calls.offsetWrite access.calls.countWrite access.calls.sourceRead pc live loaded
  have body := ctr_xor_native_observed base _ access.xor start path.done_running (path.keeps_code loaded)
  obtain ⟨exitPC, _, _, _, _⟩ := ctr_xor_call_registers (wrapperXorSite s) access.xor
  rw [wrapperCipher]
  exact ⟨path.append body, exitPC.trans returnPC⟩

theorem ctr_wrapper_success_observed (base : BitVec 64) (s : Arm64.State) (key : AES128Key)
    (access : WrapperSuccessAccess s) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (wrapperSuccessEvents s) (executeCtrSuccess s) := by
  have entry := wrapper_capacity_observed base s access.calls.entry pc live loaded
  obtain ⟨expansion, returnPC⟩ :=
    wrapper_expand_observed base s key access.calls room keyBytes pc live (entry.keeps_code loaded)
  have front := entry.append expansion
  obtain ⟨cipher, finishPC⟩ := wrapper_xor_observed base s access returnPC front.done_running (front.keeps_code loaded)
  have path := front.append cipher
  have done : (runDecoded wrapperReturnCode (wrapperCipher s)).status = .Running := by
    rw [wrapper_return_decoded]
    exact (ctr_success_registers s key access room keyBytes).2.2.2.1.trans live
  have finish := native_observed_fragment (routine := .wrapper) wrapper_replay_bound.2.2.2.2.2.2.2 finishPC
    (path.keeps_code loaded) done
  rw [wrapper_return_decoded] at finish
  exact path.append finish

theorem ctr_wrapper_success_replay (base : BitVec 64) (s : Arm64.State) (key : AES128Key)
    (access : WrapperSuccessAccess s) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (executeCtrSuccess s) :=
  ⟨wrapperSuccessEvents s, ctr_wrapper_success_observed base s key access room keyBytes pc live loaded⟩

def wrapperSuccessBudget (count : Nat) : Nat := 42 + expandBudget + ctrXorBudget count

theorem wrapper_success_event_bound (s : Arm64.State) (key : AES128Key) (a : WrapperSuccessAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    (wrapperSuccessEvents s).length ≤ wrapperSuccessBudget (inputCount s).toNat := by
  have enough : ¬ (outputCapacity s).toNat < 24 := by omega
  have count := (wrapper_call_effect s key a.calls room encoded).2.2.2.2.1
  have expansion := expand_event_bound (wrapperExpandSite s)
  have cipher := ctr_xor_event_bound (wrapperXorSite s) a.xor
  rw [count] at cipher
  simp only [wrapperSuccessEvents, wrapperCapacityEvents, wrapperExpandEvents, wrapperExpandCallEvents,
    wrapperCipherEvents, wrapperXorCallEvents, preparedCallEvents, List.length_append, List.length_singleton,
    decodedEvents_length, decide_eq_false enough]
  change (19 + (3 + (expandEvents (wrapperExpandSite s)).length) +
    (11 + (ctrXorEvents (wrapperXorSite s)).length)) + 9 ≤ _
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left expansion 3) 19)
    (Nat.add_le_add_left cipher 11)) 9) (by
      unfold wrapperSuccessBudget
      rw [show ∀ e c : Nat, 19 + (3 + e) + (11 + c) + 9 = 42 + e + c by omega])

structure WrapperPublic (s t : Arm64.State) : Prop where
  registers : PublicRegisters [0#5, 1#5, 2#5, 3#5, 30#5] s t
  count : inputCount s = inputCount t
  capacity : outputCapacity s = outputCapacity t
  offset : s.mem.read64 (s.readReg64 .x2 + 8#64) = t.mem.read64 (t.readReg64 .x2 + 8#64)

private theorem wrapper_capacity_public {s t : Arm64.State} (same : WrapperPublic s t)
    (aS : RejectionAccess s) (aT : RejectionAccess t) : wrapperCapacityEvents s = wrapperCapacityEvents t := by
  unfold wrapperCapacityEvents
  rw [(ctr_capacity_events s aS).1, (ctr_capacity_events t aT).1, same.registers.pc, same.registers.stack,
    show s.readReg64 .x2 = t.readReg64 .x2 from same.registers.values 2#5 (by decide),
    show s.readReg64 .x3 = t.readReg64 .x3 from same.registers.values 3#5 (by decide), same.capacity, same.count]

set_option maxRecDepth 8192 in
private theorem wrapper_expansion_public {base : BitVec 64} {s t : Arm64.State} (keyS keyT : AES128Key)
    (same : WrapperPublic s t) (pc : s.pc = CtrRoutine.wrapper.address base)
    (aS : WrapperCallAccess s) (aT : WrapperCallAccess t)
    (roomS : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (roomT : 24 + (inputCount t).toNat ≤ (outputCapacity t).toNat)
    (keyBytesS : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = keyS[i].toBitVec)
    (keyBytesT : ∀ i : Fin 16, t.mem.read8 (atByte (t.readReg64 .x0) i.val) = keyT[i].toBitVec)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base (ctrCapacityBranch s).mem) (codeT : CtrCodeLoaded base (ctrCapacityBranch t).mem) :
    wrapperExpandEvents s = wrapperExpandEvents t := by
  let left := ctrCapacityBranch s
  let right := ctrCapacityBranch t
  obtain ⟨prepareS, atS, returnS⟩ := wrapper_expand_start base s aS.entry roomS pc liveS codeS
  obtain ⟨prepareT, atT, returnT⟩ := wrapper_expand_start base t aT.entry roomT (same.registers.pc.symm.trans pc) liveT codeT
  obtain ⟨sourceS, _, _, _, _, cursorS, spS, _, _⟩ := ctr_accepted_entry_effect s aS.entry roomS
  obtain ⟨sourceT, _, _, _, _, cursorT, spT, _, _⟩ := ctr_accepted_entry_effect t aT.entry roomT
  have guardPC : left.pc = right.pc := cursorS.trans ((congrArg (· + 0x4c#64) same.registers.pc).trans cursorT.symm)
  have guardSP : left.sp = right.sp := spS.trans ((congrArg (fun p => p - 96#64 - 704#64) same.registers.stack).trans spT.symm)
  have setup (w : Arm64.State) : decodedEvents wrapperExpandArguments w = stepEvents w.pc w.sp [[], []] := rfl
  have args : decodedEvents wrapperExpandArguments left = decodedEvents wrapperExpandArguments right := by rw [setup, setup, guardPC, guardSP]
  have after (w : Arm64.State) : (runDecoded wrapperExpandArguments w).pc = w.pc + 8#64 ∧
      (runDecoded wrapperExpandArguments w).sp = w.sp := by
    change (runDecoded [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0, .addSubImm .W64 .ADD .x1 .sp 0#12 false] w).pc = _ ∧
      (runDecoded [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0, .addSubImm .W64 .ADD .x1 .sp 0#12 false] w).sp = _
    simp only [runDecoded]
    exact ⟨by change w.pc + 4#64 + 4#64 = _; simp [BitVec.add_assoc], rfl⟩
  have call := prepared_call_public 0x39c#64 args ((after left).1.trans ((congrArg (· + 8#64) guardPC).trans (after right).1.symm))
    ((after left).2.trans (guardSP.trans (after right).2.symm))
  obtain ⟨keyPtrS, scheduleS, _, _, _, stackS, _⟩ := expand_call_effect left
  obtain ⟨keyPtrT, scheduleT, _, _, _, stackT, _⟩ := expand_call_effect right
  rw [show runDecoded expandCallCode left = wrapperExpandSite s by unfold wrapperExpandSite; rfl] at keyPtrS scheduleS stackS
  rw [show runDecoded expandCallCode right = wrapperExpandSite t by unfold wrapperExpandSite; rfl] at keyPtrT scheduleT stackT
  have publicArgs : PublicRegisters [0#5, 1#5, 30#5] (wrapperExpandSite s) (wrapperExpandSite t) := by
    refine ⟨atS.trans atT.symm, stackS.trans (guardSP.trans stackT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (keyPtrS.trans sourceS).trans ((same.registers.values 0#5 (by decide)).trans (keyPtrT.trans sourceT).symm)
    · exact scheduleS.trans (guardSP.trans scheduleT.symm)
    · exact returnS.trans returnT.symm
  have expanded := expand_call_public_trace keyS keyT publicArgs atS aS.expand aT.expand
    (wrapper_expand_bytes s keyS aS.entry roomS aS.keyOutsideSave keyBytesS) (wrapper_expand_bytes t keyT aT.entry roomT aT.keyOutsideSave keyBytesT)
    prepareS.done_running prepareT.done_running (prepareS.keeps_code codeS) (prepareT.keeps_code codeT)
  exact congrArg₂ List.append call expanded

theorem wrapper_expanded_registers (s : Arm64.State) (key : AES128Key)
    (entry : RejectionAccess s) (expansion : ExpandCallAccess (wrapperExpandSite s))
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, (wrapperExpandSite s).mem.read8 (atByte ((wrapperExpandSite s).readReg64 .x0) i.val) = key[i].toBitVec) :
    let out := wrapperExpanded s
    out.readReg64 .x20 = s.readReg64 .x1 ∧ out.readReg64 .x21 = s.readReg64 .x2 ∧
      out.readReg64 .x22 = s.readReg64 .x3 ∧ out.readReg64 .x23 = inputCount s ∧ out.sp = wrapperStack s := by
  obtain ⟨_, source, target, dst, count, _, sp, _, _⟩ := ctr_accepted_entry_effect s entry room
  obtain ⟨x20, x21, x22, x23⟩ := expand_setup_keeps (ctrCapacityBranch s)
  rw [← wrapperExpandSite] at x20 x21 x22 x23
  have before : (wrapperExpandSite s).sp = (ctrCapacityBranch s).sp := by
    unfold wrapperExpandSite
    exact (expand_call_effect (ctrCapacityBranch s)).2.2.2.2.2.1
  obtain ⟨_, _, stack, _, saved, _⟩ := expand_call_ref (wrapperExpandSite s) key expansion encoded
  unfold wrapperExpanded
  exact ⟨(saved 3).trans (x20.trans source), (saved 4).trans (x21.trans target),
    (saved 5).trans (x22.trans dst), (saved 6).trans (x23.trans count), stack.trans (before.trans sp)⟩

def WrapperOffsetPreserved (s : Arm64.State) : Prop := ∀ j : Fin 8,
  let p := atByte (s.readReg64 .x2 + 8#64) j.val
  96 ≤ (p - savedFrame s).toNat ∧ OutsideWrapperCalls s p

theorem wrapper_input_offset (s : Arm64.State) (key : AES128Key) (a : WrapperCallAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (preserves : WrapperOffsetPreserved s) :
    (wrapperHeader s).mem.read64 (s.readReg64 .x2 + 8#64) = s.mem.read64 (s.readReg64 .x2 + 8#64) := by
  rw [← wrapper_xor_site_memory s a]
  apply read64_eq_of_cells
  intro j
  exact (wrapper_setup_frame s key a room encoded _ (preserves j).2).trans (writeWords_outside _ _ _ _ _ (preserves j).1)

set_option maxRecDepth 8192 in
private theorem wrapper_cipher_public {base : BitVec 64} {s t : Arm64.State} (keyS keyT : AES128Key)
    (same : WrapperPublic s t)
    (aS : WrapperSuccessAccess s) (aT : WrapperSuccessAccess t)
    (roomS : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat) (roomT : 24 + (inputCount t).toNat ≤ (outputCapacity t).toNat)
    (encodedS : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = keyS[i].toBitVec)
    (encodedT : ∀ i : Fin 16, t.mem.read8 (atByte (t.readReg64 .x0) i.val) = keyT[i].toBitVec)
    (preservesS : WrapperOffsetPreserved s) (preservesT : WrapperOffsetPreserved t)
    (pcS : (wrapperExpanded s).pc = CtrRoutine.wrapper.address base + 0x58#64)
    (pcT : (wrapperExpanded t).pc = CtrRoutine.wrapper.address base + 0x58#64)
    (liveS : (wrapperExpanded s).status = .Running) (liveT : (wrapperExpanded t).status = .Running)
    (codeS : CtrCodeLoaded base (wrapperExpanded s).mem) (codeT : CtrCodeLoaded base (wrapperExpanded t).mem) :
    wrapperCipherEvents s = wrapperCipherEvents t := by
  let expandedS := wrapperExpanded s
  let expandedT := wrapperExpanded t
  let headerS := wrapperHeader s
  let headerT := wrapperHeader t
  obtain ⟨_, inputS, targetS, _, spS⟩ := wrapper_expanded_registers s keyS aS.calls.entry aS.calls.expand roomS
    (wrapper_expand_bytes s keyS aS.calls.entry roomS aS.calls.keyOutsideSave encodedS)
  obtain ⟨_, inputT, targetT, _, spT⟩ := wrapper_expanded_registers t keyT aT.calls.entry aT.calls.expand roomT
    (wrapper_expand_bytes t keyT aT.calls.entry roomT aT.calls.keyOutsideSave encodedT)
  have workspace : wrapperStack s = wrapperStack t := congrArg (fun p => p - 96#64 - 704#64) same.registers.stack
  have stack := spS.trans (workspace.trans spT.symm)
  have headers : PublicRegisters [21#5, 22#5] expandedS expandedT := by
    refine ⟨pcS.trans pcT.symm, stack, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact inputS.trans ((same.registers.values 2#5 (by decide)).trans inputT.symm)
    · exact targetS.trans ((same.registers.values 3#5 (by decide)).trans targetT.symm)
  obtain ⟨_, _, statusS, cursorS, _⟩ := ctr_header_effect expandedS aS.calls.offsetWrite aS.calls.countWrite
  obtain ⟨_, _, statusT, _, _⟩ := ctr_header_effect expandedT aT.calls.offsetWrite aT.calls.countWrite
  obtain ⟨head, next⟩ := observed_fragment_public (routine := .wrapper) wrapper_replay_bound.2.2.2.1
    (by decide +kernel) (by decide +kernel) headers pcS codeS codeT (statusS.trans liveS) (statusT.trans liveT)
  have ready : PublicRegisters [21#5, 22#5] headerS headerT := by unfold headerS headerT wrapperHeader; exact next
  have atSetup : headerS.pc = CtrRoutine.wrapper.address base + 0x64#64 := by
    unfold headerS wrapperHeader
    rw [cursorS, pcS, BitVec.add_assoc]
    rfl
  have frontS := native_observed_fragment (routine := .wrapper) wrapper_replay_bound.2.2.2.1 pcS codeS (statusS.trans liveS)
  have frontT := native_observed_fragment (routine := .wrapper) wrapper_replay_bound.2.2.2.1 pcT codeT (statusT.trans liveT)
  have loadS : CtrCodeLoaded base headerS.mem := by unfold headerS wrapperHeader; exact frontS.keeps_code codeS
  have loadT : CtrCodeLoaded base headerT.mem := by unfold headerT wrapperHeader; exact frontT.keeps_code codeT
  have setupLive (u : Arm64.State) (read : (wrapperHeader u).mem.canRead (sourceOffsetAddr (wrapperHeader u)) 8 = true)
      (status : (wrapperHeader u).status = .Running) : (runDecoded wrapperXorArguments (wrapperHeader u)).status = .Running := by
    rw [← (prepared_pc_status wrapperXorArguments 0x470#64 (wrapperHeader u)).2, wrapper_xor_code,
      (ctr_helper_call_effect (wrapperHeader u) read).2.2.2.2.2.2.2.2.1]
    exact status
  have checkedS : headerS.status = .Running := by unfold headerS wrapperHeader; exact statusS.trans liveS
  have checkedT : headerT.status = .Running := by unfold headerT wrapperHeader; exact statusT.trans liveT
  obtain ⟨argEffects, callReady⟩ := observed_fragment_public (routine := .wrapper) wrapper_replay_bound.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) ready atSetup loadS loadT (setupLive s aS.calls.sourceRead checkedS)
    (setupLive t aT.calls.sourceRead checkedT)
  have call := prepared_call_public 0x470#64 argEffects callReady.pc callReady.stack
  obtain ⟨pathS, enteredS, linkS⟩ := wrapper_xor_start base s aS.calls.offsetWrite aS.calls.countWrite aS.calls.sourceRead pcS liveS codeS
  obtain ⟨pathT, enteredT, linkT⟩ := wrapper_xor_start base t aT.calls.offsetWrite aT.calls.countWrite aT.calls.sourceRead pcT liveT codeT
  obtain ⟨scheduleS, counterS, srcS, dstS, sizeS, modeS, stackS, _⟩ := wrapper_call_effect s keyS aS.calls roomS encodedS
  obtain ⟨scheduleT, counterT, srcT, dstT, sizeT, modeT, stackT, _⟩ := wrapper_call_effect t keyT aT.calls roomT encodedT
  have srcOffset := (wrapper_input_offset s keyS aS.calls roomS encodedS preservesS).trans
    (same.offset.trans (wrapper_input_offset t keyT aT.calls roomT encodedT preservesT).symm)
  have arguments : PublicRegisters [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 30#5] (wrapperXorSite s) (wrapperXorSite t) := by
    refine ⟨enteredS.trans enteredT.symm, stackS.trans (workspace.trans stackT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact scheduleS.trans (workspace.trans scheduleT.symm)
    · exact counterS.trans ((same.registers.values 1#5 (by decide)).trans counterT.symm)
    · exact srcS.trans ((congrArg₂ (· + ·) (same.registers.values 2#5 (by decide)) srcOffset).trans srcT.symm)
    · exact dstS.trans ((congrArg (· + 24#64) (same.registers.values 3#5 (by decide))).trans dstT.symm)
    · exact sizeS.trans (same.count.trans sizeT.symm)
    · exact modeS.trans modeT.symm
    · exact linkS.trans linkT.symm
  have cipher := ctr_xor_public_trace arguments enteredS aS.xor aT.xor pathS.done_running pathT.done_running
    (pathS.keeps_code codeS) (pathT.keeps_code codeT)
  exact congrArg₂ List.append (congrArg₂ List.append head call) cipher

set_option maxRecDepth 8192 in
private theorem wrapper_return_trace {base : BitVec 64} (s : Arm64.State) (key : AES128Key) (a : WrapperSuccessAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    {events : List InstructionObservation} (path : CtrNativeRun base s events (wrapperCipher s)) :
    decodedEvents wrapperReturnCode (wrapperCipher s) =
      [nextEvent (wrapperCipher s).pc (wrapperStack s) []] ++
        ctrFrameLeaveEvents ((wrapperCipher s).pc + 4#64) (wrapperStack s) (s.readReg64 .lr) ctrLocals := by
  let cipher := wrapperCipher s
  let exit := wrapperExit s
  have cipherStack : cipher.sp = wrapperStack s := by
    unfold cipher wrapperCipher
    exact (ctr_xor_call_registers (wrapperXorSite s) a.xor).2.1.trans (wrapper_call_effect s key a.calls room encoded).2.2.2.2.2.2.1
  obtain ⟨_, memory, cursor, stack, _⟩ := ctr_status_effect cipher
  have exitStack : exit.sp = wrapperStack s := stack.trans cipherStack
  have frame : exit.sp + ctrLocals.zeroExtend 64 = savedFrame s := by
    rw [exitStack]
    exact BitVec.sub_add_cancel _ _
  have aligned : ((exit.sp + ctrLocals.zeroExtend 64) &&& 15#64 == 0#64) = true := by
    rw [frame, a.calls.entry.frameAligned]
    rfl
  have grant (i : Fin 12) : exit.mem.canRead (exit.sp + ctrLocals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frame, show exit.mem = cipher.mem from memory]
    exact path.keeps_read _ _ (a.calls.entry.frameRead i)
  have returned := (ctr_success_registers s key a room encoded).2.1
  unfold executeCtrSuccess at returned
  change (runDecoded (callerLeave ctrLocals) exit).pc = _ at returned
  rw [leave_caller exit ctrLocals aligned grant] at returned
  have return_address (u : Arm64.State) (locals : BitVec 12) :
      (Crypto.HMACSHA256.ARM64.restoreState (Crypto.Poly1305.ARM64.releaseLocals u locals) 96#64).pc =
        u.mem.read64 (u.sp + locals.zeroExtend 64 + 8#64) := by
    simp only [Crypto.HMACSHA256.ARM64.restoreState, Crypto.Poly1305.ARM64.releaseLocals,
      Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64]
  rw [return_address] at returned
  have status : decodedEvents [ctrSuccessStatus] cipher = [nextEvent cipher.pc cipher.sp []] := rfl
  have tail := ctr_frame_leave_events exit ctrLocals (s.readReg64 .lr) aligned grant returned
  rw [show wrapperReturnCode = [ctrSuccessStatus] ++ callerLeave ctrLocals from rfl, decodedEvents_append, status, cipherStack,
    show runDecoded [ctrSuccessStatus] cipher = exit from rfl, tail, exitStack, show exit.pc = cipher.pc + 4#64 from cursor]

set_option maxRecDepth 8192 in
theorem ctr_wrapper_success_public_trace {base : BitVec 64} {s t : Arm64.State} (keyS keyT : AES128Key)
    (same : WrapperPublic s t) (pc : s.pc = CtrRoutine.wrapper.address base)
    (aS : WrapperSuccessAccess s) (aT : WrapperSuccessAccess t)
    (roomS : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat) (roomT : 24 + (inputCount t).toNat ≤ (outputCapacity t).toNat)
    (encodedS : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = keyS[i].toBitVec)
    (encodedT : ∀ i : Fin 16, t.mem.read8 (atByte (t.readReg64 .x0) i.val) = keyT[i].toBitVec)
    (keepsS : WrapperOffsetPreserved s) (keepsT : WrapperOffsetPreserved t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : wrapperSuccessEvents s = wrapperSuccessEvents t := by
  have pcT := same.registers.pc.symm.trans pc
  have head := wrapper_capacity_public same aS.calls.entry aT.calls.entry
  have startS := wrapper_capacity_observed base s aS.calls.entry pc liveS codeS
  have startT := wrapper_capacity_observed base t aT.calls.entry pcT liveT codeT
  have guardCodeS := startS.keeps_code codeS
  have guardCodeT := startT.keeps_code codeT
  have expand := wrapper_expansion_public keyS keyT same pc aS.calls aT.calls roomS roomT encodedS encodedT liveS liveT guardCodeS guardCodeT
  obtain ⟨expandedS, atCipherS⟩ := wrapper_expand_observed base s keyS aS.calls roomS encodedS pc liveS guardCodeS
  obtain ⟨expandedT, atCipherT⟩ := wrapper_expand_observed base t keyT aT.calls roomT encodedT pcT liveT guardCodeT
  have setupS := startS.append expandedS
  have setupT := startT.append expandedT
  have cipherCodeS := setupS.keeps_code codeS
  have cipherCodeT := setupT.keeps_code codeT
  have cipher := wrapper_cipher_public keyS keyT same aS aT roomS roomT encodedS encodedT keepsS keepsT
    atCipherS atCipherT setupS.done_running setupT.done_running cipherCodeS cipherCodeT
  obtain ⟨cipherS, afterS⟩ := wrapper_xor_observed base s aS atCipherS setupS.done_running cipherCodeS
  obtain ⟨cipherT, afterT⟩ := wrapper_xor_observed base t aT atCipherT setupT.done_running cipherCodeT
  have lastS := wrapper_return_trace s keyS aS roomS encodedS (setupS.append cipherS)
  have lastT := wrapper_return_trace t keyT aT roomT encodedT (setupT.append cipherT)
  have workspace : wrapperStack s = wrapperStack t := congrArg (fun p => p - 96#64 - 704#64) same.registers.stack
  have tail : decodedEvents wrapperReturnCode (wrapperCipher s) = decodedEvents wrapperReturnCode (wrapperCipher t) := by
    rw [lastS, lastT, afterS, afterT, workspace, show s.readReg64 .lr = t.readReg64 .lr from same.registers.values 30#5 (by decide)]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head expand) cipher) tail

theorem ctr_wrapper_rejection_replay (base : BitVec 64) (s : Arm64.State) (access : RejectionAccess s)
    (short : (outputCapacity s).toNat < 24 + (inputCount s).toNat)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (rejectExecution s) := by
  obtain ⟨head, guard⟩ := capacity_replay (CtrRoutine.wrapper.address base) s access pc live (loaded .wrapper)
  have entry := CtrNativeRun.of_replay (routine := .wrapper) guard (capacity_path_permitted _)
  obtain ⟨guardPC, _, _, _, status, _, _, _⟩ := reject_execution_effect s access short
  have finishPC := guardPC.trans (congrArg (· + 0x88#64) pc)
  obtain ⟨tail, finish⟩ := native_fragment (routine := .wrapper) reject_path_bound.2.2 finishPC
    (entry.keeps_code loaded) (status.trans live)
  exact ⟨head ++ tail, entry.append finish⟩

end Crypto.AES128CTR.ARM64
