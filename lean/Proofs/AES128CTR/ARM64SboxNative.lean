import Proofs.AES128CTR.ARM64SboxNativeCore
import Proofs.AES128CTR.ARM64SboxExecution
import Proofs.AES128CTR.ARM64SboxTrace
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine stepEvents nextEvent
  reserveLocals reserve_locals releaseLocals release_locals subImm addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length)

theorem sbox_native_boundary :
    checkStraightLine (routineImage sboxInstructions) 0 sboxEnter = true ∧
    checkStraightLine (routineImage sboxInstructions) 12 sboxLoadCode = true ∧
    checkStraightLine (routineImage sboxInstructions) 0x5f8 (sboxStoreCode 4) = true ∧
    checkStraightLine (routineImage sboxInstructions) 0x608 sboxLeave = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply sbox_checked_slice <;> decide +kernel

private def sboxAfterLoad (s : Arm64.State) := runDecoded sboxLoadCode (runDecoded sboxEnter s)
private def sboxAfterStore (s : Arm64.State) := runDecoded (sboxStoreCode 4) s

private def sboxPrefixEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents sboxEnter s ++ decodedEvents sboxLoadCode (runDecoded sboxEnter s)

private def sboxSuffixEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents (sboxStoreCode 4) s ++ decodedEvents sboxLeave (sboxAfterStore s)

def sboxEvents (s : Arm64.State) : List InstructionObservation :=
  let input := sboxAfterLoad s
  (sboxPrefixEvents s ++ sboxStepsEvents sboxSteps input) ++ sboxSuffixEvents (executeSboxCore input)

private def sboxStepEventCount (op : SboxStep) : Nat :=
  match op with
  | .multiply site => (multiplyPrelude (multiplyDisplacements.get site)).length + 8 * multiplyIterationCode.length
  | _ => (sboxStepCode op).length

private theorem multiply_loop_event_count (count : Nat) (s : Arm64.State) :
    (multiplyLoopEvents count s).length = count * multiplyIterationCode.length := by
  induction count generalizing s with
  | zero => rfl
  | succ n ih => simp only [multiplyLoopEvents, List.length_append, decodedEvents_length, ih, Nat.succ_mul, Nat.add_comm]

private theorem sbox_step_event_count (op : SboxStep) (s : Arm64.State) :
    (sboxOperationEvents op s).length = sboxStepEventCount op := by
  cases op <;> simp [sboxOperationEvents, sboxStepEventCount, decodedEvents_length, multiplyStackEvents, multiply_loop_event_count]

private theorem sbox_steps_event_count (steps : List SboxStep) (s : Arm64.State) :
    (sboxStepsEvents steps s).length = (steps.map sboxStepEventCount).sum := by
  induction steps generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [sboxStepsEvents, List.length_append, sbox_step_event_count, List.map_cons, List.sum_cons, ih]

def sboxBudget : Nat := 16 + (sboxSteps.map sboxStepEventCount).sum

theorem sbox_event_count (s : Arm64.State) : (sboxEvents s).length = sboxBudget := by
  simp only [sboxEvents, sboxPrefixEvents, sboxSuffixEvents, sboxBudget, List.length_append, decodedEvents_length, sbox_steps_event_count]
  change 3 + 4 + (sboxSteps.map sboxStepEventCount).sum + (4 + 5) = 16 + (sboxSteps.map sboxStepEventCount).sum
  rw [Nat.add_right_comm]

attribute [local irreducible] runDecoded sboxEnter sboxLoadCode sboxStoreCode sboxLeave executeSboxCore

private theorem sbox_prefix_native (base : BitVec 64) (s : Arm64.State) (access : SboxAccess s)
    (pc : s.pc = CtrRoutine.sbox.address base) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    let out := sboxAfterLoad s
    CtrNativeRun base s (sboxPrefixEvents s) out ∧
      out.status = .Running ∧ out.pc = CtrRoutine.sbox.address base + 0x1c#64 ∧
      out.sp = sboxStack s ∧ sboxBuffer out = sboxBuffer s ∧ SboxScratch out := by
  let entered := runDecoded sboxEnter s
  obtain ⟨_, stack, align, status, passed, pointer, _⟩ := sbox_enter_effect s access.aligned access.saveWrite
  have firstPC : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 0 := pc.trans (BitVec.add_zero _).symm
  have active : entered.status = .Running := status.trans live
  have front := native_observed_fragment (routine := .sbox) sbox_native_boundary.1 firstPC loaded active
  have data (i : Fin 8) : entered.mem.canRead (sboxBuffer entered + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [pointer]
    exact front.keeps_read _ _ (access.dataRead i)
  obtain ⟨_, ptr, _, inputLive, inputSP, inputPC, _⟩ := sbox_load_effect entered data
  have atLoad : entered.pc = CtrRoutine.sbox.address base + 12#64 := passed.trans (congrArg (· + 12#64) pc)
  have inputRunning : (sboxAfterLoad s).status = .Running := inputLive.trans active
  have load := native_observed_fragment (routine := .sbox) sbox_native_boundary.2.1 atLoad
    (front.keeps_code loaded) inputRunning
  have execution := front.append load
  have outStack : (sboxAfterLoad s).sp = sboxStack s := inputSP.trans stack
  refine ⟨execution, inputRunning, ?_, outStack, ptr.trans pointer, ⟨?_, ?_, ?_⟩⟩
  · change (runDecoded sboxLoadCode entered).pc = _
    rw [inputPC, atLoad, BitVec.add_assoc]
    rfl
  · unfold Arm64.State.spAligned
    rw [outStack]
    simpa only [beq_iff_eq] using access.aligned
  · intro slot i
    rw [outStack]
    exact execution.keeps_read _ _ (access.stackRead slot i)
  · intro slot i
    rw [outStack]
    exact (execution.keeps_write _ _).trans (access.stackWrite slot i)

private theorem sbox_suffix_native (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = CtrRoutine.sbox.address base + 0x5f8#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) (aligned : s.spAligned = true)
    (writes : ∀ i : Fin 8, s.mem.canWrite (sboxBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (reads : ∀ i : Fin 4, s.mem.canRead (sboxSavedBase s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    CtrNativeRun base s (sboxSuffixEvents s) (runDecoded sboxLeave (sboxAfterStore s)) := by
  let stored := sboxAfterStore s
  obtain ⟨_, _, _, _, storeStatus, storeSP, storePC, _⟩ := sbox_store_effect 4 s aligned writes
  change stored.sp = _ at storeSP
  have active : stored.status = .Running := storeStatus.trans live
  have store := native_observed_fragment (routine := .sbox) sbox_native_boundary.2.2.1 pc loaded active
  have atLeave : stored.pc = CtrRoutine.sbox.address base + 0x608#64 := by
    change (runDecoded (sboxStoreCode 4) s).pc = _
    rw [storePC, pc, BitVec.add_assoc]
    rfl
  have storeAligned : stored.spAligned = true := by unfold Arm64.State.spAligned; rw [storeSP]; exact aligned
  have saveRead (i : Fin 4) : stored.mem.canRead (sboxSavedBase stored.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [storeSP]
    exact store.keeps_read _ _ (reads i)
  have done := (sbox_leave_effect stored storeAligned saveRead).2.2.1.trans active
  have leave := native_observed_fragment (routine := .sbox) sbox_native_boundary.2.2.2 atLeave
    (store.keeps_code loaded) done
  exact store.append leave

theorem sbox_native_observed (base : BitVec 64) (s : Arm64.State) (access : SboxAccess s)
    (pc : s.pc = CtrRoutine.sbox.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (sboxEvents s) (executeSbox s) := by
  let input := sboxAfterLoad s
  let body := executeSboxCore input
  obtain ⟨front, active, atBody, inputSP, inputPtr, scratch⟩ := sbox_prefix_native base s access pc live loaded
  have core := sbox_core_native base input atBody scratch active (front.keeps_code loaded)
  obtain ⟨_, endScratch, bodySP, bodyStatus, cursor, bodyFrame⟩ := sbox_core_effect input scratch
  have kept := front.append core
  have atStore : body.pc = CtrRoutine.sbox.address base + 0x5f8#64 := by
    rw [cursor, atBody, BitVec.add_assoc]
    rfl
  have outPtr : sboxBuffer body = sboxBuffer s := bodyFrame.pointers.data.trans inputPtr
  have outSP : body.sp = sboxStack s := bodySP.trans inputSP
  have writes (i : Fin 8) : body.mem.canWrite (sboxBuffer body + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [outPtr, kept.keeps_write]
    exact access.dataWrite i
  have reads (i : Fin 4) : body.mem.canRead (sboxSavedBase body.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [outSP]
    exact kept.keeps_read _ _ (access.saveRead i)
  have suffix := sbox_suffix_native base body atStore (bodyStatus.trans active) (kept.keeps_code loaded)
    endScratch.aligned writes reads
  exact kept.append suffix

theorem sbox_native_replay (base : BitVec 64) (s : Arm64.State) (access : SboxAccess s)
    (pc : s.pc = CtrRoutine.sbox.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (executeSbox s) :=
  ⟨sboxEvents s, sbox_native_observed base s access pc live loaded⟩

private def sboxEnterEvents (pc sp : BitVec 64) : List InstructionObservation :=
  let top := sp - 288#64
  ⟨pc, pc + 4#64, sp, top, []⟩ :: stepEvents (pc + 4#64) top
    [[⟨true, top + 256#64, 8⟩, ⟨true, top + 264#64, 8⟩],
     [⟨true, top + 272#64, 8⟩, ⟨true, top + 280#64, 8⟩]]

set_option maxRecDepth 8192 in
private theorem sbox_enter_events (s : Arm64.State) (access : SboxAccess s) :
    decodedEvents sboxEnter s = sboxEnterEvents s.pc s.sp := by
  have shape : sboxEnter = [subImm .sp .sp sboxFrameSize] ++
      [.stp .W64 .x19 .x20 (.Offset .sp 256), .stp .W64 .x21 .x22 (.Offset .sp 272)] := by unfold sboxEnter; rfl
  have d0 := access.saveWrite 0
  have d1 := access.saveWrite 1
  have d2 := access.saveWrite 2
  have d3 := access.saveWrite 3
  simp [sboxSavedBase, sboxStack, BitVec.add_assoc] at d0 d1 d2 d3
  have aligned := access.aligned
  change (s.sp - 288#64) &&& 15#64 = 0#64 at aligned
  have effect : Arm64.execInstWithSvc Arm64.noSyscalls (subImm .sp .sp sboxFrameSize) s = reserveLocals s sboxFrameSize :=
    reserve_locals s sboxFrameSize
  rw [shape, decodedEvents_append]
  simp only [decodedEvents, runDecoded, instructionObservation, effect, dataAccesses]
  simp (config := {decide := true}) [sboxEnterEvents, decodedEvents, stepEvents, nextEvent, instructionObservation, dataAccesses,
    reserveLocals, sboxFrameSize, subImm, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.State.spAligned, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.MemWidth.bytes,
    d0, d1, d2, d3, aligned, BitVec.add_assoc]

private def sboxLeaveEvents (pc sp link : BitVec 64) : List InstructionObservation :=
  stepEvents pc sp [[], [⟨false, sp + 272#64, 8⟩, ⟨false, sp + 280#64, 8⟩],
    [⟨false, sp + 256#64, 8⟩, ⟨false, sp + 264#64, 8⟩]] ++
    [⟨pc + 12#64, pc + 16#64, sp, sp + 288#64, []⟩, ⟨pc + 16#64, link, sp + 288#64, sp + 288#64, []⟩]

set_option maxRecDepth 8192 in
private theorem sbox_leave_events (s : Arm64.State) (aligned : s.spAligned = true)
    (reads : ∀ i : Fin 4, s.mem.canRead (sboxSavedBase s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents sboxLeave s = sboxLeaveEvents s.pc s.sp (s.readReg64 .lr) := by
  have shape : sboxLeave = [sboxClearStatus, .ldp .W64 false .x21 .x22 (.Offset .sp 272), .ldp .W64 false .x19 .x20 (.Offset .sp 256)] ++
      ([addImm .sp .sp sboxFrameSize] ++ [.ret .lr]) := by unfold sboxLeave; rfl
  have d0 := reads 0
  have d1 := reads 1
  have d2 := reads 2
  have d3 := reads 3
  simp [sboxSavedBase, BitVec.add_assoc] at d0 d1 d2 d3
  change ((s.sp &&& 15#64) == 0#64) = true at aligned
  have effect (u : Arm64.State) : Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp sboxFrameSize) u =
      releaseLocals u sboxFrameSize := release_locals u sboxFrameSize
  rw [shape, decodedEvents_append, decodedEvents_append]
  simp only [decodedEvents, runDecoded, instructionObservation, effect]
  simp (config := {decide := true}) [sboxLeaveEvents, decodedEvents, stepEvents, nextEvent, instructionObservation, dataAccesses,
    runDecoded, releaseLocals, sboxFrameSize, addImm, sboxClearStatus, Arm64.execMoveWide, Arm64.State.readReg, Arm64.Reg.x0, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.State.spAligned, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.State.readReg64, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.lr,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.MemWidth.bytes, d0, d1, d2, d3, aligned, BitVec.add_assoc]

private theorem public_sbox_pointers {s t u v : Arm64.State} (same : PublicRegisters [0#5, 30#5] s t)
    (left : SboxPointers s u) (right : SboxPointers t v) (pc : u.pc = v.pc) (sp : u.sp = v.sp) :
    PublicRegisters [0#5, 30#5] u v := by
  refine ⟨pc, sp, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact left.data.trans ((same.values 0#5 (by decide)).trans right.data.symm)
  · exact left.returnAddress.trans ((same.values 30#5 (by decide)).trans right.returnAddress.symm)

set_option maxRecDepth 8192 in
private theorem sbox_prefix_public (base : BitVec 64) (s t : Arm64.State) (left : SboxAccess s) (right : SboxAccess t)
    (same : PublicRegisters [0#5, 30#5] s t) (pc : s.pc = CtrRoutine.sbox.address base)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (finishS : (sboxAfterLoad s).status = .Running) (finishT : (sboxAfterLoad t).status = .Running) :
    sboxPrefixEvents s = sboxPrefixEvents t ∧ PublicRegisters [0#5, 30#5] (sboxAfterLoad s) (sboxAfterLoad t) := by
  let opened := runDecoded sboxEnter s
  let other := runDecoded sboxEnter t
  obtain ⟨_, spS, _, statusS, pcS, ptrS, linkS⟩ := sbox_enter_effect s left.aligned left.saveWrite
  obtain ⟨_, spT, _, statusT, pcT, ptrT, linkT⟩ := sbox_enter_effect t right.aligned right.saveWrite
  have atS : opened.pc = CtrRoutine.sbox.address base + 12#64 := pcS.trans (congrArg (· + 12#64) pc)
  have atT : other.pc = CtrRoutine.sbox.address base + 12#64 :=
    pcT.trans (congrArg (· + 12#64) (same.pc.symm.trans pc))
  have enterS := native_observed_fragment (routine := .sbox) sbox_native_boundary.1
    (pc.trans (BitVec.add_zero _).symm) codeS (statusS.trans liveS)
  have enterT := native_observed_fragment (routine := .sbox) sbox_native_boundary.1
    ((same.pc.symm.trans pc).trans (BitVec.add_zero _).symm) codeT (statusT.trans liveT)
  have loadS := replay_observed_fragment (routine := .sbox) sbox_native_boundary.2.1 atS (enterS.keeps_code codeS) finishS
  have loadT := replay_observed_fragment (routine := .sbox) sbox_native_boundary.2.1 atT (enterT.keeps_code codeT) finishT
  have before : PublicRegisters [0#5, 30#5] opened other :=
    public_sbox_pointers same ⟨ptrS, linkS⟩ ⟨ptrT, linkT⟩ (atS.trans atT.symm)
      (spS.trans ((congrArg (· - 288#64) same.stack).trans spT.symm))
  have noFlags : needsFlags sboxLoadCode = false := by decide +kernel
  obtain ⟨middle, next⟩ := replay_public loadS loadT before (by intro h; rw [noFlags] at h; cases h) (by decide +kernel)
  have head : decodedEvents sboxEnter s = decodedEvents sboxEnter t := by
    rw [sbox_enter_events s left, sbox_enter_events t right, same.pc, same.stack]
  exact ⟨congrArg₂ List.append head middle, next⟩

set_option maxRecDepth 8192 in
private theorem sbox_suffix_public (base : BitVec 64) (s t : Arm64.State)
    (same : PublicRegisters [0#5, 30#5] s t) (pc : s.pc = CtrRoutine.sbox.address base + 0x5f8#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (alignedS : s.spAligned = true) (alignedT : t.spAligned = true)
    (writesS : ∀ i : Fin 8, s.mem.canWrite (sboxBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writesT : ∀ i : Fin 8, t.mem.canWrite (sboxBuffer t + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readsS : ∀ i : Fin 4, s.mem.canRead (sboxSavedBase s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readsT : ∀ i : Fin 4, t.mem.canRead (sboxSavedBase t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    sboxSuffixEvents s = sboxSuffixEvents t := by
  let stored := sboxAfterStore s
  let other := sboxAfterStore t
  obtain ⟨_, _, _, _, statusS, _, _, _⟩ := sbox_store_effect 4 s alignedS writesS
  obtain ⟨_, _, _, _, statusT, _, _, _⟩ := sbox_store_effect 4 t alignedT writesT
  have runS := replay_observed_fragment (routine := .sbox) sbox_native_boundary.2.2.1 pc codeS (statusS.trans liveS)
  have runT := replay_observed_fragment (routine := .sbox) sbox_native_boundary.2.2.1
    (same.pc.symm.trans pc) codeT (statusT.trans liveT)
  have noFlags : needsFlags (sboxStoreCode 4) = false := by decide +kernel
  obtain ⟨first, ready⟩ := replay_public runS runT same (by intro h; rw [noFlags] at h; cases h) (by decide +kernel)
  have nativeS := CtrNativeRun.of_replay (routine := .sbox) runS (Crypto.Poly1305.ARM64.checkStraightLine_permitted sbox_native_boundary.2.2.1)
  have nativeT := CtrNativeRun.of_replay (routine := .sbox) runT (Crypto.Poly1305.ARM64.checkStraightLine_permitted sbox_native_boundary.2.2.1)
  have stackS : stored.sp = s.sp := (sbox_store_effect 4 s alignedS writesS).2.2.2.2.2.1
  have stackT : other.sp = t.sp := (sbox_store_effect 4 t alignedT writesT).2.2.2.2.2.1
  have canS (i : Fin 4) : stored.mem.canRead (sboxSavedBase stored.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stackS]; exact nativeS.keeps_read _ _ (readsS i)
  have canT (i : Fin 4) : other.mem.canRead (sboxSavedBase other.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stackT]; exact nativeT.keeps_read _ _ (readsT i)
  have second : decodedEvents sboxLeave stored = decodedEvents sboxLeave other := by
    rw [sbox_leave_events stored (by unfold Arm64.State.spAligned; rw [stackS]; exact alignedS) canS,
      sbox_leave_events other (by unfold Arm64.State.spAligned; rw [stackT]; exact alignedT) canT,
      show stored.pc = other.pc from ready.pc, show stored.sp = other.sp from ready.stack,
      show stored.readReg64 .lr = other.readReg64 .lr from ready.values 30#5 (by decide)]
  exact congrArg₂ List.append first second

set_option maxRecDepth 8192 in
theorem sbox_public_trace (base : BitVec 64) (s t : Arm64.State) (left : SboxAccess s) (right : SboxAccess t)
    (same : PublicRegisters [0#5, 30#5] s t) (pc : s.pc = CtrRoutine.sbox.address base)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    sboxEvents s = sboxEvents t := by
  let inputS := sboxAfterLoad s
  let inputT := sboxAfterLoad t
  let bodyS := executeSboxCore inputS
  let bodyT := executeSboxCore inputT
  obtain ⟨frontS, activeS, atS, spS, dataS, scratchS⟩ := sbox_prefix_native base s left pc liveS codeS
  obtain ⟨frontT, activeT, atT, spT, dataT, scratchT⟩ :=
    sbox_prefix_native base t right (same.pc.symm.trans pc) liveT codeT
  obtain ⟨head, publicInput⟩ := sbox_prefix_public base s t left right same pc liveS liveT codeS codeT activeS activeT
  have trace := sbox_core_public base inputS inputT atS ⟨publicInput.pc, publicInput.stack, by simp⟩
    scratchS scratchT activeS activeT (frontS.keeps_code codeS) (frontT.keeps_code codeT)
  have coreS := sbox_core_native base inputS atS scratchS activeS (frontS.keeps_code codeS)
  have coreT := sbox_core_native base inputT atT scratchT activeT (frontT.keeps_code codeT)
  have ranS := frontS.append coreS
  have ranT := frontT.append coreT
  obtain ⟨_, endS, stackS, statusS, pcS, frameS⟩ := sbox_core_effect inputS scratchS
  obtain ⟨_, endT, stackT, statusT, pcT, frameT⟩ := sbox_core_effect inputT scratchT
  have close : bodyS.pc = CtrRoutine.sbox.address base + 0x5f8#64 := by rw [pcS, atS, BitVec.add_assoc]; rfl
  have beforeReturn : PublicRegisters [0#5, 30#5] bodyS bodyT :=
    public_sbox_pointers publicInput frameS.pointers frameT.pointers
      (pcS.trans ((congrArg (· + 0x5dc#64) publicInput.pc).trans pcT.symm))
      (stackS.trans (publicInput.stack.trans stackT.symm))
  have writesS (i : Fin 8) : bodyS.mem.canWrite (sboxBuffer bodyS + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frameS.pointers.data, dataS, ranS.keeps_write]; exact left.dataWrite i
  have writesT (i : Fin 8) : bodyT.mem.canWrite (sboxBuffer bodyT + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frameT.pointers.data, dataT, ranT.keeps_write]; exact right.dataWrite i
  have readsS (i : Fin 4) : bodyS.mem.canRead (sboxSavedBase bodyS.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stackS, spS]; exact ranS.keeps_read _ _ (left.saveRead i)
  have readsT (i : Fin 4) : bodyT.mem.canRead (sboxSavedBase bodyT.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stackT, spT]; exact ranT.keeps_read _ _ (right.saveRead i)
  have tail := sbox_suffix_public base bodyS bodyT beforeReturn close (statusS.trans activeS) (statusT.trans activeT)
    (ranS.keeps_code codeS) (ranT.keeps_code codeT) endS.aligned endT.aligned writesS writesT readsS readsT
  exact congrArg₂ List.append (congrArg₂ List.append head trace) tail

end Crypto.AES128CTR.ARM64
