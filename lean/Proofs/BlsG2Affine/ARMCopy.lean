import Proofs.BlsG2Affine.ARMContext
import Proofs.BlsFp12Conjugate.ARMCopy
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsG2Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word copied_word copied_outside Word)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copy_pair Copied)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)

set_option maxRecDepth 10000 in
private theorem copy_prefix (s : Arm64.State)
    (d : (copiedRegion (pairTarget s) 12).Valid) (r : (copiedRegion (pairSource s) 12).Valid)
    (shares : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) 12).Disjoint (copiedRegion (pairSource s) 12))
    (readable : ∀ i : Fin 12, s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin 12, s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : n ≤ 6) :
    Copied s (runDecoded (List.replicate n copyPair).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [runDecoded], by simp [runDecoded], by simp [runDecoded], rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := runDecoded (List.replicate n copyPair).flatten s
    have old := ih (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < 12 := by omega
    have fitHigh : 2 * n + 1 < 12 := by omega
    have rl : mid.mem.canRead (pairSource mid) 8 = true := by
      rw [old.memory, old.source, ← lo]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n, fitLow⟩)
    have rh : mid.mem.canRead (pairSource mid + 8#64) 8 = true := by
      rw [old.memory, old.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n + 1, fitHigh⟩)
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n, fitLow⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n + 1, fitHigh⟩
    obtain ⟨memory, src, dst, pc, live, stack, dstSaved, srcSaved⟩ := copy_pair mid rl rh wl wh
    have same : Crypto.BlsFp12Conjugate.ARM64.copyPair = copyPair := rfl
    rw [same] at memory src dst pc live stack dstSaved srcSaved
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, run_append]
    refine ⟨?_, ?_, ?_, ?_, live.trans old.live, stack.trans old.stack,
      dstSaved.trans old.dstSaved, srcSaved.trans old.srcSaved⟩
    · rw [memory, old.memory, old.source, old.target, ← lo]
      have low := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n) 12 d r shares
        (Nat.le_refl _) fitLow
      have high := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n + 1) 12 d r shares
        (by omega) fitHigh
      rw [← lo] at hi
      rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc] at high
      rw [low, high]
      have width : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      simp only [copyWords, writeWords]
      have address (a : Word) : a + BitVec.ofNat 64 (8 * (2 * n + 1)) =
          a + BitVec.ofNat 64 (8 * (2 * n)) + 8#64 := by
        rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [← address (pairTarget s), ← address (pairSource s)]
      rfl
    · rw [pc, old.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [src, old.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, old.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

private def copyPairEvents (pc sp src dst : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[⟨false,src,8⟩,⟨false,src+8#64,8⟩]⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,[⟨true,dst,8⟩,⟨true,dst+8#64,8⟩]⟩]

set_option maxRecDepth 15000 in
private theorem copy_pair_events (s : State)
    (r0 : s.mem.canRead (pairSource s) 8 = true) (r1 : s.mem.canRead (pairSource s+8#64) 8 = true)
    (w0 : s.mem.canWrite (pairTarget s) 8 = true) (w1 : s.mem.canWrite (pairTarget s+8#64) 8 = true) :
    decodedEvents copyPair s = copyPairEvents s.pc s.sp (pairSource s) (pairTarget s) := by
  simp (config := {decide := true}) [pairSource,pairTarget,State.readReg64,RegFile.read,Reg.x11,Reg.x12] at r0 r1 w0 w1
  simp (config := {decide := true}) [copyPair,copyPairEvents,pairSource,pairTarget,decodedEvents,instructionObservation,
    dataAccesses,MemWidth.bytes,execute,execInstWithSvc,execLdp,execStp,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,evalAddrMode,State.setMem,Memory.readSized,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,
    r0,r1,w0,w1,BitVec.add_assoc]

private def copyEvents (pc sp src dst : Address) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => copyEvents pc sp src dst n ++
      copyPairEvents (pc+BitVec.ofNat 64 (8*n)) sp (src+BitVec.ofNat 64 (16*n)) (dst+BitVec.ofNat 64 (16*n))

private theorem copy_prefix_events (s : State)
    (d : (copiedRegion (pairTarget s) 12).Valid) (r : (copiedRegion (pairSource s) 12).Valid)
    (shares : pairTarget s = pairSource s ∨
       (copiedRegion (pairTarget s) 12).Disjoint (copiedRegion (pairSource s) 12))
    (readable : ∀ i : Fin 12, s.mem.canRead (pairSource s+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true)
    (writable : ∀ i : Fin 12, s.mem.canWrite (pairTarget s+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true)
    (n : Nat) (fits : n ≤ 6) :
    decodedEvents (List.replicate n copyPair).flatten s =
      copyEvents s.pc s.sp (pairSource s) (pairTarget s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t := runDecoded (List.replicate n copyPair).flatten s
    have done : Copied s t n := copy_prefix s d r shares readable writable n (by omega)
    have lo : 8*(2*n) = 16*n := by omega
    have hi : 8*(2*n+1) = 16*n+8 := by omega
    have r0 : t.mem.canRead (pairSource t) 8 = true := by
      rw [done.memory,done.source,← lo]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2*n,by omega⟩)
    have r1 : t.mem.canRead (pairSource t+8#64) 8 = true := by
      rw [done.memory,done.source,BitVec.add_assoc,← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add,← hi]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2*n+1,by omega⟩)
    have w0 : t.mem.canWrite (pairTarget t) 8 = true := by
      rw [done.memory,done.target,← lo,copyWords,writeWords_canWrite]
      exact writable ⟨2*n,by omega⟩
    have w1 : t.mem.canWrite (pairTarget t+8#64) 8 = true := by
      rw [done.memory,done.target,BitVec.add_assoc,← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add,← hi,copyWords,writeWords_canWrite]
      exact writable ⟨2*n+1,by omega⟩
    simp only [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      decodedEvents_append,ih (by omega),copyEvents]
    change _ ++ decodedEvents copyPair t = _
    rw [copy_pair_events t r0 r1 w0 w1,done.pc,done.stack,done.source,done.target]


private def copySetup (i : Fin 2) : List Instr :=
  [addImm .x11 .sp 0, addImm .x12 .x19 (BitVec.ofNat 12 (96 * i.val))]

private theorem setup_source (i : Fin 2) (s : State) :
    pairSource (runDecoded (copySetup i) s) = s.sp := by
  fin_cases i <;>
    simp (config := {decide := true}) [copySetup, pairSource, runDecoded, execute, execInstWithSvc,
      execAddSubImm, addImm, evalAddSub, addWithCarry64_add, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

private theorem setup_target (i : Fin 2) (s : State) :
    pairTarget (runDecoded (copySetup i) s) = s.readReg64 .x19 + BitVec.ofNat 64 (96 * i.val) := by
  fin_cases i <;>
    simp (config := {decide := true}) [copySetup, pairTarget, runDecoded, execute, execInstWithSvc,
      execAddSubImm, addImm, evalAddSub, addWithCarry64_add, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

private theorem setup_events (i : Fin 2) (s : State) :
    decodedEvents (copySetup i) s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  simp [copySetup, decodedEvents, instructionObservation, dataAccesses,
      addImm, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

private theorem copy_words_value (m : Arm64.Memory) (dst src : Address) :
    (Crypto.BlsFp6Neg.readFp2 (copyWords m dst src 12) dst).values =
      (Crypto.BlsFp6Neg.readFp2 m src).values := by
  have field (off : Nat) (fit : off ≤ 6) :
      readWords (copyWords m dst src 12) (dst + BitVec.ofNat 64 (8 * off)) =
        readWords m (src + BitVec.ofNat 64 (8 * off)) := by
    apply words_from_read
    intro index
    have low := copied_word m dst src 12 (off + index.val) (by have := index.isLt; omega) (by decide)
    rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at low
    rw [low]
    fin_cases index <;> simp [readWords, nthWord, BitVec.add_zero]
  unfold Crypto.BlsFp6Neg.readFp2 Crypto.BlsFp2Add.Coefficients.values
  have low := field 0 (by decide)
  have high := field 6 (by decide)
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at low high
  rw [low, high]

def copyObservations (i : Fin 2) (pc sp result : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩] ++
    copyEvents (pc + 8#64) sp sp (result + BitVec.ofNat 64 (96 * i.val)) 6

structure CopyResult {base : Address} (c : Invocation base) (i : Fin 2) (s out : State) (offset : Nat) : Prop where
  path : LinkedExecution (imageAt base) s (copyObservations i s.pc s.sp (s.readReg64 .x19)) out
  pc : out.pc = base + BitVec.ofNat 64 (offset + 56)
  live : out.status = .Running
  pointers : Pointers c.cpu out
  value : read (layout c.cpu) out.mem (.output i) = read (layout c.cpu) s.mem (.temporary 0)
  outside : ∀ p, ¬((Operand.output i).area (layout c.cpu)).Contains p → out.mem.cells p = s.mem.cells p
  platform : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.BlsFp6Mul.ARM64.keepPlatform s out

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem copy_result {base : Address} (c : Invocation base) (i : Fin 2) {s : State} {offset : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (live : s.status = .Running)
    (ptr : Pointers c.cpu s) (ctx : Context base c.cpu s) (checked : Checked offset (copyResult i)) :
    CopyResult c i s (runDecoded (copyResult i) s) offset := by
  let setup := runDecoded (copySetup i) s
  let src := Operand.temporary 0
  let dst := Operand.output i
  let layout := layout c.cpu
  have eqSrc : pairSource setup = src.address layout := by
    rw [setup_source, ptr.work]
    simp [src, Operand.address, Operand.buffer, Operand.offset, Layout.region, layout]
  have eqDst : pairTarget setup = dst.address layout := by
    rw [setup_target, ptr.result]
    rfl
  have setupMem : setup.mem = s.mem := by
    simp [setup, copySetup, runDecoded, execInstWithSvc, execAddSubImm, addImm, evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC]
  have valid := valid_layout c
  have d : (copiedRegion (pairTarget setup) 12).Valid := eqDst ▸ dst.valid valid
  have r : (copiedRegion (pairSource setup) 12).Valid := eqSrc ▸ src.valid valid
  have apart : (copiedRegion (pairTarget setup) 12).Disjoint (copiedRegion (pairSource setup) 12) := by
    rw [eqDst, eqSrc]
    exact Operand.disjoint valid (show Operand.output i ≠ Operand.temporary 0 from by intro eq; cases eq)
  have read (j : Fin 12) : setup.mem.canRead (pairSource setup + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
    rw [setupMem, eqSrc]
    exact caller_region_read _ _ (src.valid valid) (ctx.readOperand c src (by decide)) _ _
      (by change 8*j.val + 8 ≤ 96; have := j.isLt; omega)
  have write (j : Fin 12) : setup.mem.canWrite (pairTarget setup + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
    rw [setupMem, eqDst]
    exact caller_region_write _ _ (dst.valid valid) (ctx.writeOperand c dst (by intro eq; cases eq)) _ _
      (by change 8*j.val + 8 ≤ 96; have := j.isLt; omega)
  have outEq : runDecoded (copyResult i) s = runDecoded (List.replicate 6 copyPair).flatten setup := by
    change runDecoded (copySetup i ++ (List.replicate 6 copyPair).flatten) s = _
    exact run_append _ _ _
  have copied := copy_prefix setup d r (.inr apart) read write 6 (by decide)
  have events := copy_prefix_events setup d r (.inr apart) read write 6 (by decide)
  have setupPc : setup.pc = s.pc + 8#64 := by
    simp [setup, copySetup, runDecoded, execInstWithSvc, execAddSubImm, addImm, evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]
  have setupSP : setup.sp = s.sp := by
    simp [setup, copySetup, runDecoded, execInstWithSvc, execAddSubImm, addImm, evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC]
  have setupLive : setup.status = s.status := by
    simp [setup, copySetup, runDecoded, execInstWithSvc, execAddSubImm, addImm, evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC]
  have observations : decodedEvents (copyResult i) s = copyObservations i s.pc s.sp (s.readReg64 .x19) := by
    change decodedEvents (copySetup i ++ (List.replicate 6 copyPair).flatten) s = _
    rw [decodedEvents_append, setup_events, show runDecoded (copySetup i) s = setup from rfl, events,
      setupPc, setupSP, setup_source, setup_target]
    rfl
  have active : (runDecoded (copyResult i) s).status = .Running := by
    rw [outEq, copied.live, setupLive, live]
  obtain ⟨trace, replay, path⟩ := wrapper_fragment checked pc (ctx.loaded .wrapper) active
  have stable := Crypto.AES128CTR.ARM64.decoded_register_frame
    Crypto.BlsFp6Mul.ARM64.keepPlatform (copyResult i) s (by fin_cases i <;> decide +kernel)
  have memory : (runDecoded (copyResult i) s).mem = copyWords s.mem (dst.address layout) (src.address layout) 12 := by
    rw [outEq, copied.memory, setupMem, eqDst, eqSrc]
  refine ⟨?_, ?_, active, ⟨(stable.regs 20#5 (by decide)).trans ptr.input,
      (stable.regs 19#5 (by decide)).trans ptr.result, ?_⟩, ?_, ?_, stable⟩
  · rw [replay.decoded_events, observations] at path
    exact path
  · rw [outEq, copied.pc, setupPc, pc, BitVec.add_assoc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 56 = (8#64 + BitVec.ofNat 64 (8 * 6)) from rfl, ← BitVec.ofNat_add]
  · rw [outEq, copied.stack, setupSP, ptr.work]
  · rw [memory]
    exact copy_words_value _ _ _
  · intro p away
    rw [memory]
    exact copied_outside s.mem (dst.address layout) (src.address layout) 12 (dst.valid valid) p away


def copyTrace (site : Site) (s : State) : List InstructionObservation :=
  match site.output with
  | .output i => copyObservations i s.pc s.sp (s.readReg64 .x19)
  | _ => []

theorem copy_trace_public (site : Site) {s t : State} (pc : s.pc = t.pc)
    (stack : s.sp = t.sp) (result : s.readReg64 .x19 = t.readReg64 .x19) :
    copyTrace site s = copyTrace site t := by
  cases h : site.output <;> simp only [copyTrace, h, pc, stack, result]

theorem copy_trace_length (site : Site) (s : State) : (copyTrace site s).length = (afterCall site).length := by
  cases h : site.output
  · simp only [copyTrace, afterCall, h, List.length_nil]
  · simp only [copyTrace, afterCall, h, List.length_nil]
  · simp only [copyTrace, afterCall, h, copyObservations, copyResult, copyEvents, copyPairEvents,
      List.length_append, List.length_cons, List.length_nil, List.flatten_cons, List.flatten_nil,
      List.replicate_succ, copyPair]
    decide

structure AfterCallResult (base : Address) (origin entry returned out : State)
    (site : Site) (offset : Nat) : Prop where
  path : LinkedExecution (imageAt base) returned (copyTrace site returned) out
  pc : out.pc = base + BitVec.ofNat 64 (offset + 4 * (afterCall site).length)
  live : out.status = .Running
  pointers : Pointers origin out
  step : Step (read (layout origin)) site entry.mem out.mem
  outside : ∀ p, ¬(site.output.area (layout origin)).Contains p → out.mem.cells p = returned.mem.cells p
  platform : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.BlsFp6Mul.ARM64.keepPlatform returned out

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem finish_call {base : Address} (c : Invocation base) {s returned : State}
    {site : Site} {offset : Nat} {events}
    (child : ChildResult base c.cpu s returned {site with output := site.destination} events)
    (atCopy : returned.pc = base + BitVec.ofNat 64 offset)
    (ptr : Pointers c.cpu returned) (ctx : Context base c.cpu returned)
    (checked : Checked offset (afterCall site)) :
    ∃ out, AfterCallResult base c.cpu s returned out site offset := by
  rcases site with ⟨out, operation⟩
  cases out with
  | input i =>
    change ChildResult base c.cpu s returned ⟨.input i, operation⟩ events at child
    exact ⟨returned, .mk (.nil _ child.live) (by simpa [afterCall] using atCopy)
      child.live ptr child.step (fun _ _ => rfl) ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  | temporary i =>
    change ChildResult base c.cpu s returned ⟨.temporary i, operation⟩ events at child
    exact ⟨returned, .mk (.nil _ child.live) (by simpa [afterCall] using atCopy)
      child.live ptr child.step (fun _ _ => rfl) ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  | output i =>
    let after := runDecoded (copyResult i) returned
    have copy := copy_result c i atCopy child.live ptr ctx checked
    have kept (a : Operand) (away : a ≠ .output i) :
        read (layout c.cpu) after.mem a = read (layout c.cpu) returned.mem a := by
      apply read_kept (valid_layout c) away.symm
      exact fun p _ outside => copy.outside p outside
    have zero : (Operand.temporary 0) ≠ .output i := by intro eq; cases eq
    refine ⟨after, ⟨copy.path, ?_, copy.live, copy.pointers, ⟨?_, ?_, ?_⟩, copy.outside, copy.platform⟩⟩
    · exact copy.pc
    · exact copy.value.trans child.step.value
    · exact (kept _ zero).trans child.step.value
    · intro a away scratchAway
      exact (kept a away).trans (child.step.keeps a scratchAway scratchAway)

end Crypto.BlsG2Affine.ARM64
