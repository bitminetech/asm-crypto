import Proofs.HKDFSHA256.Code
import Proofs.HKDFSHA256.Reference
import Proofs.HMACSHA256.ARM64NativeExecution

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Reference Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (Addr decodeRange routineAddress programAt entry
  NativeExecution hmacLocal local_running_before fetch_at decodedEvents)

def extractStack (s : Arm64.State) : Addr := s.sp - 16#64

def extractSaved (s : Arm64.State) : Arm64.Memory :=
  (s.mem.write64 (extractStack s) (s.readReg64 .x29)).write64
    (extractStack s + 8#64) (s.readReg64 .lr)

def extractCallee (base : Addr) (s : Arm64.State) : Arm64.State :=
  let stack := extractStack s
  let ret := routineAddress base extract + 12#64
  ((((s.setMem (extractSaved s)).writeReg64 .sp stack).writeReg64 .x29 stack).writeReg64 .lr ret)
    |>.setPC (routineAddress base entry)

def extractReturn (s : Arm64.State) : Arm64.State :=
  let savedFP := s.mem.read64 s.sp
  let savedLR := s.mem.read64 (s.sp + 8#64)
  (((s.writeReg64 .sp (s.sp + 16#64)).writeReg64 .x29 savedFP).writeReg64 .lr savedLR).setPC savedLR

def extractEntryCode : List Arm64.Instr := [
  .stp .W64 .x29 .lr (.PreIndex .sp (-16#64)),
  .addSubImm .W64 .ADD .x29 .sp 0#12 false,
  .bl (-312#64)]

def extractReturnCode : List Arm64.Instr := [
  .ldp .W64 false .x29 .lr (.PostIndex .sp 16#64),
  .ret .lr]

theorem extractEntry_decoded : decodeRange extract 0 3 = some extractEntryCode := by
  decide +kernel

theorem extractReturn_decoded : decodeRange extract 12 2 = some extractReturnCode := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem extract_enter (base : Addr) (s : Arm64.State)
    (pc : s.pc = routineAddress base extract)
    (aligned : s.spAligned = true) (frameAligned : extractStack s &&& 15#64 = 0#64)
    (first : s.mem.canWrite (extractStack s) 8 = true)
    (second : s.mem.canWrite (extractStack s + 8#64) 8 = true) :
    runDecoded extractEntryCode s = extractCallee base s := by
  have entryMask : s.sp &&& 15#64 = 0#64 := by simpa [Arm64.State.spAligned] using aligned
  have firstWrite : s.mem.canWrite (s.sp + 18446744073709551600#64) 8 = true := by
    simpa only [extractStack, BitVec.sub_eq_add_neg] using first
  have secondWrite : s.mem.canWrite (s.sp + 18446744073709551608#64) 8 = true := by
    simpa [extractStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using second
  have stackMask : (s.sp + 18446744073709551600#64) &&& 15#64 = 0#64 := by
    simpa only [extractStack, BitVec.sub_eq_add_neg] using frameAligned
  simp (config := {decide := true}) [extractEntryCode, runDecoded,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    aligned, Arm64.State.spAligned, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, addWithCarry64_add, extractCallee, extractSaved, extractStack, pc,
    routineAddress, entry, extract, entryMask, stackMask, firstWrite, secondWrite, BitVec.sub_eq_add_neg, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem extract_leave (s : Arm64.State) (aligned : s.spAligned = true)
    (first : s.mem.canRead s.sp 8 = true) (second : s.mem.canRead (s.sp + 8#64) 8 = true) :
    runDecoded extractReturnCode s = extractReturn s := by
  simp (config := {decide := true}) [extractReturnCode, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, aligned, first, second, extractReturn, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write]

private def saveFrame : Arm64.Instr := .stp .W64 .x29 .lr (.PreIndex .sp (-16#64))
private def makeFrame : Arm64.Instr := .addSubImm .W64 .ADD .x29 .sp 0#12 false
private def callHmac : Arm64.Instr := .bl (-312#64)
private def restoreFrame : Arm64.Instr := .ldp .W64 false .x29 .lr (.PostIndex .sp 16#64)
private def returnCaller : Arm64.Instr := .ret .lr

def extractProgram (base : Addr) : Arm64.Program := programAt extract (routineAddress base extract)

private abbrev retire := Arm64.execInstWithSvc Arm64.noSyscalls

set_option maxRecDepth 8192 in
theorem extract_prefix_fetched (base : Addr) (s : Arm64.State)
    (pc : s.pc = routineAddress base extract) (live : s.status = .Running)
    (loaded : (extractProgram base).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (frameAligned : extractStack s &&& 15#64 = 0#64)
    (first : s.mem.canWrite (extractStack s) 8 = true)
    (second : s.mem.canWrite (extractStack s + 8#64) 8 = true) :
    NativeExecution base s (decodedEvents extractEntryCode s) (extractCallee base s) := by
  let saved := retire saveFrame s
  let setup := retire makeFrame saved
  have complete : retire callHmac setup = extractCallee base s :=
    extract_enter base s pc aligned frameAligned first second
  have liveOut : (retire callHmac setup).status = .Running := by
    rw [complete]
    exact live
  have liveSetup := local_running_before callHmac setup (by decide) liveOut
  have liveSaved := local_running_before makeFrame saved (by decide) liveSetup
  have savedPC : saved.pc = routineAddress base extract + 4#64 := by
    change (retire saveFrame s).pc = _
    rw [sequential_pc saveFrame (by decide) s liveSaved, pc]
  have setupPC : setup.pc = routineAddress base extract + 8#64 := by
    change (retire makeFrame saved).pc = _
    rw [sequential_pc makeFrame (by decide) saved liveSetup, savedPC, BitVec.add_assoc]
    rfl
  have loadedSaved : (extractProgram base).CodeLoaded saved.mem :=
    permitted_codeLoaded saveFrame (by decide) s loaded
  have loadedSetup : (extractProgram base).CodeLoaded setup.mem :=
    permitted_codeLoaded makeFrame (by decide) saved loadedSaved
  have fetchedSave := fetch_at extract (routineAddress base extract) s 0 saveFrame loaded
    (by simpa using pc) (by decide) (by decide +kernel)
  have fetchedSetup := fetch_at extract (routineAddress base extract) saved 4 makeFrame loadedSaved
    savedPC (by decide) (by decide +kernel)
  have fetchedCall := fetch_at extract (routineAddress base extract) setup 8 callHmac loadedSetup
    setupPC (by decide) (by decide +kernel)
  rw [← complete]
  exact .cons (Crypto.HMACSHA256.ARM64.LinkedImage.hkdfExtract base) (by decide) live fetchedSave
    (.cons (Crypto.HMACSHA256.ARM64.LinkedImage.hkdfExtract base) (by decide) liveSaved fetchedSetup
      (.cons (Crypto.HMACSHA256.ARM64.LinkedImage.hkdfExtract base) (by decide) liveSetup fetchedCall (.nil _ liveOut)))

set_option maxRecDepth 8192 in
theorem extract_suffix_fetched (base : Addr) (s : Arm64.State)
    (pc : s.pc = routineAddress base extract + 12#64) (live : s.status = .Running)
    (loaded : (extractProgram base).CodeLoaded s.mem) (aligned : s.spAligned = true)
    (first : s.mem.canRead s.sp 8 = true) (second : s.mem.canRead (s.sp + 8#64) 8 = true) :
    NativeExecution base s (decodedEvents extractReturnCode s) (extractReturn s) := by
  let restored := retire restoreFrame s
  have complete : retire returnCaller restored = extractReturn s :=
    extract_leave s aligned first second
  have liveOut : (retire returnCaller restored).status = .Running := by
    rw [complete]
    exact live
  have liveRestored := local_running_before returnCaller restored (by decide) liveOut
  have restoredPC : restored.pc = routineAddress base extract + 16#64 := by
    change (retire restoreFrame s).pc = _
    rw [sequential_pc restoreFrame (by decide) s liveRestored, pc, BitVec.add_assoc]
    rfl
  have loadedRestored : (extractProgram base).CodeLoaded restored.mem :=
    permitted_codeLoaded restoreFrame (by decide) s loaded
  have fetchedRestore := fetch_at extract (routineAddress base extract) s 12 restoreFrame loaded
    pc (by decide) (by decide +kernel)
  have fetchedReturn := fetch_at extract (routineAddress base extract) restored 16 returnCaller loadedRestored
    restoredPC (by decide) (by decide +kernel)
  rw [← complete]
  exact .cons (Crypto.HMACSHA256.ARM64.LinkedImage.hkdfExtract base) (by decide) live fetchedRestore
    (.cons (Crypto.HMACSHA256.ARM64.LinkedImage.hkdfExtract base) (by decide) liveRestored fetchedReturn (.nil _ liveOut))

def extractEntryEvents (base : Addr) (sp : Addr) : List InstructionObservation :=
  let pc := routineAddress base extract
  let frame := sp - 16#64
  [⟨pc, pc + 4#64, sp, frame, [⟨true, frame, 8⟩, ⟨true, frame + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, frame, frame, []⟩,
   ⟨pc + 8#64, routineAddress base entry, frame, frame, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem extract_entry_events (base : Addr) (s : Arm64.State)
    (pc : s.pc = routineAddress base extract)
    (aligned : s.spAligned = true) (frameAligned : extractStack s &&& 15#64 = 0#64)
    (first : s.mem.canWrite (extractStack s) 8 = true)
    (second : s.mem.canWrite (extractStack s + 8#64) 8 = true) :
    decodedEvents extractEntryCode s = extractEntryEvents base s.sp := by
  have entryMask : s.sp &&& 15#64 = 0#64 := by simpa [Arm64.State.spAligned] using aligned
  have firstWrite : s.mem.canWrite (s.sp + 18446744073709551600#64) 8 = true := by
    simpa only [extractStack, BitVec.sub_eq_add_neg] using first
  have secondWrite : s.mem.canWrite (s.sp + 18446744073709551608#64) 8 = true := by
    simpa [extractStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using second
  have stackMask : (s.sp + 18446744073709551600#64) &&& 15#64 = 0#64 := by
    simpa only [extractStack, BitVec.sub_eq_add_neg] using frameAligned
  simp (config := {decide := true}) [extractEntryCode, extractEntryEvents, decodedEvents,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, aligned, Arm64.State.spAligned, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, pc, entryMask,
    stackMask, firstWrite, secondWrite, BitVec.sub_eq_add_neg, BitVec.add_assoc, routineAddress, entry, extract]

def extractReturnEvents (pc sp link : Addr) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp + 16#64, [⟨false, sp, 8⟩, ⟨false, sp + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, link, sp + 16#64, sp + 16#64, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem extract_return_events (s : Arm64.State) (aligned : s.spAligned = true)
    (first : s.mem.canRead s.sp 8 = true) (second : s.mem.canRead (s.sp + 8#64) 8 = true) :
    decodedEvents extractReturnCode s = extractReturnEvents s.pc s.sp (s.mem.read64 (s.sp + 8#64)) := by
  simp (config := {decide := true}) [extractReturnCode, extractReturnEvents, decodedEvents,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, aligned, first, second, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write]

end Crypto.HKDFSHA256.ARM64
