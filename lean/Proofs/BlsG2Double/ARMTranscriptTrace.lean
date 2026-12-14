import Proofs.BlsG2Double.ARMSerial
import Proofs.BlsG2Double.ARMZeroTrace
import Proofs.BlsG2Double.ARMSelectTrace
import Proofs.BlsG2Double.ARMStageTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Double.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsG1Double (selectMemory)
open Crypto.BlsG1Double.ARM64 (observation)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay run_append addImm subImm reserve_locals reserveLocals release_locals releaseLocals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events enter_code enteredState
  restore_code_events restoreCode saveCode writeWords_canRead)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ChaCha20.ARM64 (execute)

structure SamePublic (s t : Arm64.State) : Prop where
  src : s.readReg64 .x1 = t.readReg64 .x1
  dst : s.readReg64 .x0 = t.readReg64 .x0
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.layout {s t : Arm64.State} (same : SamePublic s t) : layout s = layout t := by
  simp only [ARM64.layout, same.src, same.dst, same.stack]

theorem observed {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {trace : List InstructionObservation} (r : Replay image s code trace out) :
    trace = decodedEvents code s := by
  induction r with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

def captureEvents (pc sp : Address) : List InstructionObservation :=
  let save := sp - 32#64
  let localsSP := sp - 512#64
  [⟨pc, pc + 4#64, sp, save, [⟨true, save, 8⟩, ⟨true, save + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, save, save, []⟩,
   ⟨pc + 8#64, pc + 12#64, save, save, [⟨true, save + 16#64, 8⟩, ⟨true, save + 24#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, save, localsSP, []⟩,
   ⟨pc + 16#64, pc + 20#64, localsSP, localsSP, []⟩,
   ⟨pc + 20#64, pc + 24#64, localsSP, localsSP, []⟩]

def releaseEvents (pc sp link : Address) : List InstructionObservation :=
  let save := sp + 480#64
  let total := sp + 512#64
  [⟨pc, pc + 4#64, sp, sp, []⟩,
   ⟨pc + 4#64, pc + 8#64, sp, save, []⟩,
   ⟨pc + 8#64, pc + 12#64, save, save, [⟨false, save + 16#64, 8⟩, ⟨false, save + 24#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, save, total, [⟨false, save, 8⟩, ⟨false, save + 8#64, 8⟩]⟩,
   ⟨pc + 16#64, link, total, total, []⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem enter_events (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 32#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 4, s.mem.canWrite (s.sp - 32#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true) :
    decodedEvents capture s = captureEvents s.pc s.sp := by
  have currentAlign : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
  have savedAlign : s.sp + 18446744073709551584#64 &&& 15#64 = 0#64 := by
    simpa only [BitVec.sub_eq_add_neg, show -32#64 = 18446744073709551584#64 from rfl] using frameAligned
  have w0 : s.mem.canWrite (s.sp + 18446744073709551584#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp + 18446744073709551592#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp + 18446744073709551600#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp + 18446744073709551608#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨3, by decide⟩
  have allocate :
      (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551135#64 true).1 =
        s.sp + 18446744073709551104#64 := by
    have sub : (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551135#64 true).1 =
        s.sp + 18446744073709551584#64 - 480#64 := addWithCarry64_sub _ 480#64
    rw [sub]
    bv_omega
  simp (config := {decide := true, maxDischargeDepth := 64}) [decodedEvents, capture, captureEvents,
    instructionObservation, dataAccesses, execInstWithSvc, execStp, execAddSubImm,
    evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setMem, State.setPC, State.advancePC, RegFile.read,
    RegFile.write, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.writeSized, State.spAligned, currentAlign, savedAlign, canWrite_write64, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, addWithCarry64_add, allocate, Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.x29,
    Reg.lr, addImm, subImm, move, w0, w1, w2, w3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
set_option linter.unusedSimpArgs false in
theorem leave_events (s : State) (aligned : released s &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 4, s.mem.canRead (released s + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true) :
    decodedEvents release s = releaseEvents s.pc s.sp (s.mem.read64 (released s + 8#64)) := by
  have r0 : s.mem.canRead (s.sp + 480#64) 8 = true := by
    simpa [released, BitVec.add_assoc] using readable ⟨0, by decide⟩
  have r1 : s.mem.canRead (s.sp + 488#64) 8 = true := by
    simpa [released, BitVec.add_assoc] using readable ⟨1, by decide⟩
  have r2 : s.mem.canRead (s.sp + 496#64) 8 = true := by
    simpa [released, BitVec.add_assoc] using readable ⟨2, by decide⟩
  have r3 : s.mem.canRead (s.sp + 504#64) 8 = true := by
    simpa [released, BitVec.add_assoc] using readable ⟨3, by decide⟩
  unfold released at aligned
  simp (config := {decide := true, maxDischargeDepth := 64}) [decodedEvents, release, releaseEvents,
    instructionObservation, dataAccesses, released, execInstWithSvc, execAddSubImm, evalAddSub, execLdp,
    State.writeReg, execMoveWide, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.readSized, State.readReg, State.readReg64, State.writeReg64, State.advancePC,
    State.setPC, State.spAligned, Reg.x19, Reg.x20, Reg.x29, Reg.lr, Reg.x0, RegFile.read, RegFile.write,
    addImm, addWithCarry64_add, BitVec.add_assoc, aligned, r0, r1, r2, r3]

theorem capture_trace {base : Word} (c : Invocation base) : decodedEvents capture c.cpu = captureEvents base c.cpu.sp := by
  rw [enter_events _ c.aligned (aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide))
    (frame_writable c), c.pc]

theorem return_trace {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 340)
    (arithmetic : PlanExecution (layout c.cpu) stages (captured c.cpu).mem s.mem) :
    decodedEvents release (emitted s) = releaseEvents (base + 468#64) (layout c.cpu).work (c.cpu.readReg64 .lr) := by
  let t := emitted s
  have selected := emission c atTail
  have stack : t.sp = (layout c.cpu).work := selected.stack.trans atTail.pointers.work
  have frame : released t = c.cpu.sp - 32#64 := by
    rw [released, stack, layout]
    bv_omega
  have aligned : released t &&& 15#64 = 0#64 := by
    rw [frame]
    exact aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide)
  have readable (i : Fin 4) :
      t.mem.canRead (released t + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true := by
    rw [frame, selected.memory, selectMemory]
    apply writeWords_canRead
    exact atTail.context.readable _ _
      (caller_region_read _ _ (saved_valid c) (fun p hit => c.readStack p (saved_inside c p hit)) _ _
        (by change _ ≤ 32; have := i.isLt; omega))
  have target : t.mem.read64 (released t + 8#64) = c.cpu.readReg64 .lr := by
    have branch := (returned c atTail arithmetic).1.returns
    change (runDecoded release t).pc = _ at branch
    rw [leave_effect t aligned readable] at branch
    exact branch
  have position : t.pc = base + 468#64 := by rw [selected.pc, atTail.pc, BitVec.add_assoc]; rfl
  rw [leave_events _ aligned readable, target, stack, position]

theorem transcript_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : Arm64.State} {e f : List InstructionObservation}
    (left : Transcript base a.cpu s e) (right : Transcript base b.cpu t f) : e = f := by
  obtain ⟨leftTail, _, _, _, _, _, _, capL, runL, pL, writesL, testL, argsL, emitL, leaveL, rfl⟩ := left.fragments
  obtain ⟨rightTail, _, _, _, _, _, _, capR, runR, pR, writesR, testR, argsR, emitR, leaveR, rfl⟩ := right.fragments
  have head : _ := (observed capL).trans
    ((capture_trace a).trans ((congrArg (captureEvents base) same.stack).trans ((capture_trace b).symm.trans (observed capR).symm)))
  have work := plan_events same.layout runL runR
  have localSP : leftTail.sp = rightTail.sp :=
    pL.pointers.work.trans ((congrArg Layout.work same.layout).trans pR.pointers.work.symm)
  have input : leftTail.readReg64 .x20 = rightTail.readReg64 .x20 :=
    pL.pointers.src.trans ((congrArg Layout.source same.layout).trans pR.pointers.src.symm)
  have output : leftTail.readReg64 .x19 = rightTail.readReg64 .x19 :=
    pL.pointers.dst.trans ((congrArg Layout.destination same.layout).trans pR.pointers.dst.symm)
  have test : decodedEvents zeroTest leftTail = decodedEvents zeroTest rightTail := by
    rw [zero_trace _ (scan_rights a pL),zero_trace _ (scan_rights b pR),pL.pc,pR.pc,localSP,input]
  have zL : Zeroed leftTail (tested leftTail) := zero_effect leftTail (scan_rights a pL)
  have zR : Zeroed rightTail (tested rightTail) := zero_effect rightTail (scan_rights b pR)
  have scanPC : (tested leftTail).pc = (tested rightTail).pc := by rw [zL.pc,zR.pc,pL.pc,pR.pc]
  have scanSP : (tested leftTail).sp = (tested rightTail).sp := by rw [zL.stack,zR.stack,localSP]
  have args : decodedEvents selectArgs (tested leftTail) = decodedEvents selectArgs (tested rightTail) := by
    rw [select_args_trace,select_args_trace,scanPC,scanSP]
  have rL : PreparedSelection (tested leftTail) (atSelect leftTail) := select_addresses (tested leftTail)
  have rR : PreparedSelection (tested rightTail) (atSelect rightTail) := select_addresses (tested rightTail)
  have copies : _ := selection_public (selection_rights a pL) (selection_rights b pR)
    rL.counter rR.counter
    ⟨by rw [rL.pc, rR.pc, scanPC], by rw [rL.sp, rR.sp, scanSP],
      by rw [rL.original, rR.original, zL.input, zR.input, input],
      by rw [rL.computed, rR.computed, scanSP],
      by rw [rL.target, rR.target, zL.output, zR.output, output]⟩ (by decide) emitL emitR
  have returned : decodedEvents release (emitted leftTail) = decodedEvents release (emitted rightTail) := by
    rw [return_trace a pL writesL,return_trace b pR writesR,same.layout,same.link]
  rw [head,work,observed testL,observed testR,test,observed argsL,observed argsR,args,copies,observed leaveL,observed leaveR,returned]

end Crypto.BlsG2Double.ARM64
