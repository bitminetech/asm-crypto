import Proofs.HMACSHA256.ARM64FinishProfileSerial
import Proofs.HMACSHA256.ARM64FinishTrace

namespace Crypto.HMACSHA256.ARM64

open Crypto.Reference Crypto.ARM64.Imported FinishProfile
open Crypto.ARM64.CallFrame (State)
open KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem FinishSHAExecution.same_trace {fast base s t out other a b e f n m auth auth'}
    (left : FinishSHAExecution fast base s out a e) (right : FinishSHAExecution fast base t other b f)
    (entry : FinishSHAEntry fast base s.cpu a n auth) (entry' : FinishSHAEntry fast base t.cpu b m auth')
    (input : s.cpu.readReg64 .x0 = t.cpu.readReg64 .x0)
    (output : s.cpu.readReg64 .x1 = t.cpu.readReg64 .x1)
    (sp : s.cpu.sp = t.cpu.sp) (link : s.cpu.readReg64 .lr = t.cpu.readReg64 .lr)
    (offset : a.offset = b.offset) (count : a.bytes.size = b.bytes.size) : e = f := by
  cases fast
  · exact left.1.same_observations right.1 input output sp link offset count
  · obtain ⟨events, _, l, rfl⟩ := left
    obtain ⟨events', _, r, rfl⟩ := right
    have lEntry : Crypto.ARM64.SHA.CallerEntry base s.cpu a n auth := entry
    have rEntry : Crypto.ARM64.SHA.CallerEntry base t.cpu b m auth' := entry'
    have off := lEntry.encoded.offset.trans (congrArg (BitVec.ofNat 64) offset)
    have known : Crypto.ARM64.SHA.PublicInputs s.cpu t.cpu :=
      ⟨sp, input, output, off.trans rEntry.encoded.offset.symm, link⟩
    obtain ⟨_, _, ⟨_, lRun, rRun⟩, _, _⟩ := Crypto.ARM64.SHA.native_paired lEntry.native rEntry.native known count
    exact congrArg (List.map Crypto.ARM64.SHA.Event.observation)
      ((l.first_return_unique lRun).2.trans (r.first_return_unique rRun).2.symm)

private theorem enter_arg (s : Arm64.State) (i : BitVec 5) (frame : Addr) (other : i ≠ 29#5) :
    (enteredState s frame).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  by_cases zero : i = 31#5
  · subst i; rfl
  · simp only [enteredState, trace_read_reg_set_pc, Arm64.Reg.x29,
      trace_read_write_reg64 _ _ _ _ zero, if_neg (fun eq => other (Arm64.Reg.gpr.inj eq).symm),
      if_neg (show Arm64.Reg.sp ≠ .gpr i from by intro h; cases h), trace_read_reg_set_mem]

private theorem events_eq {os : System} {fast : Bool} {off count : Nat}
    (part : FinishLocalRange off count) (s : Arm64.State) :
    rangeEvents (armFinish os fast) off count s = rangeEvents finish off count s := by
  simp only [rangeEvents, finish_local_decode os fast part]

private theorem branch_events (os : System) (fast : Bool) (site : FinishCallSite)
    {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    rangeEvents (armFinish os fast) site.offset 1 s = rangeEvents (armFinish os fast) site.offset 1 t := by
  have decoded : decodeRange (armFinish os fast) site.offset 1 =
      some [.bl (BitVec.ofInt 64 (armSHAOffset os fast - site.offset))] := by
    cases os <;> cases fast <;> cases site <;> decide +kernel
  simp [rangeEvents, decoded, decodedEvents, instructionObservation, Arm64.execInstWithSvc,
    Arm64.State.writeReg64, Arm64.State.setPC, dataAccesses, pc, sp]

theorem ProfileFinishBody.same_trace {fast os base} {s t out other : State} {a b k0 k1}
    (left : ProfileFinishBody fast os base ⟨enteredState s.cpu 224#64, s.fpcr⟩ out a k0)
    (right : ProfileFinishBody fast os base ⟨enteredState t.cpu 224#64, t.fpcr⟩ other b k1)
    (same : FinishPublic s.cpu t.cpu a b) :
    left.localFront = right.localFront ∧ left.innerTrace = right.innerTrace ∧
      left.localMiddle = right.localMiddle ∧ left.outerTrace = right.outerTrace := by
  let u := enteredState s.cpu 224#64
  let v := enteredState t.cpu 224#64
  have pc : u.pc = v.pc := congrArg (· + 28#64) same.pc
  have sp : u.sp = v.sp := congrArg (· - 224#64) same.sp
  have innerPC := left.innerReturn.trans right.innerReturn.symm
  have innerSP := left.innerSP.trans (sp.trans right.innerSP.symm)
  have innerKey : left.afterInner.cpu.readReg64 .x19 = right.afterInner.cpu.readReg64 .x19 := by
    rw [left.innerKey, right.innerKey]
    change (enteredState s.cpu 224#64).readReg64 (.gpr 1) = (enteredState t.cpu 224#64).readReg64 (.gpr 1)
    rw [enter_arg s.cpu 1 _ (by decide), enter_arg t.cpu 1 _ (by decide)]
    exact same.key
  have enterL : (profileInnerCall os fast base u).status = .Running := by
    have entry := left.innerEntry
    cases fast
    · exact (show CallerEntry _ _ _ _ from entry).running
    · exact (show Crypto.ARM64.SHA.CallerEntry _ _ _ _ _ from entry).running
  have enterR : (profileInnerCall os fast base v).status = .Running := by
    have entry := right.innerEntry
    cases fast
    · exact (show CallerEntry _ _ _ _ from entry).running
    · exact (show Crypto.ARM64.SHA.CallerEntry _ _ _ _ _ from entry).running
  have innerSetup := range_agree_on (before := []) (after := [])
    (by cases os <;> cases fast <;> decide +kernel) (finish_inner_args os fast u) (finish_inner_args os fast v)
    (show (finishInnerArgs u).status = .Running from enterL)
    (show (finishInnerArgs v).status = .Running from enterR) pc sp (by simp [RegistersAgree])
  have innerBranch := branch_events os fast .inner
    (show (finishInnerArgs u).pc = (finishInnerArgs v).pc from congrArg (· + 12#64) pc)
    (show (finishInnerArgs u).sp = (finishInnerArgs v).sp from sp)
  obtain ⟨inL, dstL, _, _, linkL, spL, _⟩ := inner_call_registers u
  obtain ⟨inR, dstR, _, _, linkR, spR, _⟩ := inner_call_registers v
  have innerInputs : (innerCallState u).readReg64 .x0 = (innerCallState v).readReg64 .x0 := by
    rw [inL, inR]
    change (enteredState s.cpu 224#64).readReg64 (.gpr 0) = (enteredState t.cpu 224#64).readReg64 (.gpr 0)
    rw [enter_arg s.cpu 0 _ (by decide), enter_arg t.cpu 0 _ (by decide)]
    exact same.input
  have innerSHA := left.innerRun.same_trace right.innerRun left.innerEntry right.innerEntry innerInputs
    (dstL.trans ((congrArg (· + 184#64) sp).trans dstR.symm))
    (spL.trans (sp.trans spR.symm)) (linkL.trans ((congrArg (· + 16#64) pc).trans linkR.symm))
    same.offset same.count
  have readyL : left.outerList.status = .Running := by
    have entry := left.outerEntry
    cases fast
    · exact (show CallerEntry _ _ _ _ from entry).running
    · exact (show Crypto.ARM64.SHA.CallerEntry _ _ _ _ _ from entry).running
  have readyR : right.outerList.status = .Running := by
    have entry := right.outerEntry
    cases fast
    · exact (show CallerEntry _ _ _ _ from entry).running
    · exact (show Crypto.ARM64.SHA.CallerEntry _ _ _ _ _ from entry).running
  have padL := run_range_running_before (by decide +kernel) left.writePad readyL
  have padR := run_range_running_before (by decide +kernel) right.writePad readyR
  have headL := run_range_running_before (by decide +kernel) left.preparePad padL
  have headR := run_range_running_before (by decide +kernel) right.preparePad padR
  have headers := range_agree_on (before := [.sp, .x19]) (after := [.sp, .x19])
    (by decide +kernel) left.writeHeader right.writeHeader headL headR innerPC innerSP (by
      intro r present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl
      · exact innerSP
      · exact innerKey)
  have headPC : left.header.pc = right.header.pc := by
    rw [run_range_end (by decide +kernel) (by decide +kernel) left.writeHeader headL,
      run_range_end (by decide +kernel) (by decide +kernel) right.writeHeader headR, innerPC]
  have mask := range_agree_on (before := [.sp, .x19]) (after := [.sp, .x19, .x8])
    (by decide +kernel) left.preparePad right.preparePad padL padR headPC (headers.2 .sp (by simp)) headers.2
  have maskPC : left.mask.pc = right.mask.pc := by
    rw [run_range_end (by decide +kernel) (by decide +kernel) left.preparePad padL,
      run_range_end (by decide +kernel) (by decide +kernel) right.preparePad padR, headPC]
  have pad := range_agree_on (before := [.sp, .x19, .x8]) (after := [])
    (by decide +kernel) left.writePad right.writePad readyL readyR maskPC (mask.2 .sp (by simp)) mask.2
  have outerPC : left.outerList.pc = right.outerList.pc := by
    rw [run_range_end (by decide +kernel) (by decide +kernel) left.writePad readyL,
      run_range_end (by decide +kernel) (by decide +kernel) right.writePad readyR, maskPC]
  have outerSP := left.outerSP.trans (sp.trans right.outerSP.symm)
  have outerSetup := range_agree_on (before := []) (after := [])
    (by cases os <;> cases fast <;> decide +kernel) (finish_outer_args os fast left.outerList)
    (finish_outer_args os fast right.outerList) readyL readyR outerPC outerSP (by simp [RegistersAgree])
  have outerBranch := branch_events os fast .outer
    (show (finishOuterArgs left.outerList).pc = (finishOuterArgs right.outerList).pc from congrArg (· + 8#64) outerPC)
    (show (finishOuterArgs left.outerList).sp = (finishOuterArgs right.outerList).sp from outerSP)
  obtain ⟨srcL, macL, lrL, stackL, _⟩ := outer_call_registers left.outerList
  obtain ⟨srcR, macR, lrR, stackR, _⟩ := outer_call_registers right.outerList
  have mac : (outerCallState left.outerList).readReg64 .x1 =
      (outerCallState right.outerList).readReg64 .x1 := by
    rw [macL, macR, left.outerMac, right.outerMac]
    change (enteredState s.cpu 224#64).readReg64 (.gpr 2) = (enteredState t.cpu 224#64).readReg64 (.gpr 2)
    rw [enter_arg s.cpu 2 _ (by decide), enter_arg t.cpu 2 _ (by decide)]
    exact same.output
  have outerSHA := left.outerRun.same_trace right.outerRun left.outerEntry right.outerEntry
    (srcL.trans ((congrArg (· + 96#64) outerSP).trans srcR.symm)) mac
    (stackL.trans (outerSP.trans stackR.symm)) (lrL.trans ((congrArg (· + 12#64) outerPC).trans lrR.symm))
    (by rfl) (by rw [hmacOuter_length, hmacOuter_length])
  refine ⟨?_, innerSHA, ?_, outerSHA⟩
  · unfold ProfileFinishBody.localFront
    exact congrArg₂ List.append innerSetup.1 innerBranch
  · unfold ProfileFinishBody.localMiddle
    rw [events_eq .header, events_eq .header, events_eq .mask, events_eq .mask,
      events_eq .pad, events_eq .pad, headers.1, mask.1, pad.1, outerSetup.1]
    exact congrArg (fun rest => (((rangeEvents finish 0x2c 6 right.afterInner.cpu ++
      rangeEvents finish 0x44 4 right.header) ++ rangeEvents finish 0x54 16 right.mask) ++
      rangeEvents (armFinish os fast) 0x94 2 right.outerList) ++ rest) outerBranch

end Crypto.HMACSHA256.ARM64
