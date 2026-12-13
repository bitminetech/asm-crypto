import Proofs.HMACSHA256.ARM64FinishProfileReturn
import Proofs.HMACSHA256.ARM64FinishPlatform

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference FinishProfile
open KeyProfile (System)
open Crypto.ARM64.CallFrame (State)
open Crypto.Baseline (Authority Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

/-- Each local span fetches the relocated helper. Both nested calls run the
checked scalar or SHA-extension image with the same per-call FPCR. -/
inductive FinishSerialSteps (fast : Bool) (os : System) (base : Addr) :
    State → List InstructionObservation → State → Prop where
  | localSteps {s t : Arm64.State} {control : BitVec 32} {events : List InstructionObservation}
      (step : RoutineLocalSteps (programAt (armFinish os fast) base) s events t) :
      FinishSerialSteps fast os base ⟨s, control⟩ events ⟨t, control⟩
  | sha {s out : State} {message : ByteList} {events : List InstructionObservation}
      (run : FinishSHAExecution fast (armSHATarget os fast base) s out message events) :
      FinishSerialSteps fast os base s events out
  | append {s mid out : State} {left right : List InstructionObservation}
      (first : FinishSerialSteps fast os base s left mid) (second : FinishSerialSteps fast os base mid right out) :
      FinishSerialSteps fast os base s (left ++ right) out

theorem FinishSerialSteps.fpcr_eq {fast : Bool} {os : System} {base : Addr} {s out : State}
    {events} (run : FinishSerialSteps fast os base s events out) : out.fpcr = s.fpcr := by
  induction run with
  | localSteps => rfl
  | sha inner =>
    cases fast
    · exact inner.2
    · obtain ⟨trace, exec, _, _⟩ := inner
      unfold Crypto.ARM64.SHA.runFramed at exec
      cases h : Crypto.ARM64.SHA.runObserved (armSHATarget os true base) trace.length _ <;> rw [h] at exec
      · contradiction
      · simp only [Option.map_some, Option.some.injEq] at exec
        exact (congrArg (fun q : State × List Crypto.ARM64.SHA.Event => q.1.fpcr) exec).symm
  | append _ _ a b => exact b.trans a

private theorem finish_range {fast : Bool} {os : System} {base : Addr} {s out : Arm64.State}
    {off count : Nat} (part : FinishLocalRange off count)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (programAt (armFinish os fast) base).CodeLoaded s.mem)
    (run : runRange finish off count s = some out) (live : out.status = .Running) :
    RoutineLocalSteps (programAt (armFinish os fast) base) s (rangeEvents (armFinish os fast) off count s) out ∧
      (rangeEvents (armFinish os fast) off count s).length = count := by
  have supported : rangeSupported (armFinish os fast) off count = true := by
    cases part <;> cases os <;> cases fast <;> decide +kernel
  have profile := (finish_local_run os fast part s).trans run
  have fits : off + 4 * count ≤ 2^64 := by cases part <;> decide
  exact routine_range_observes pc fits loaded supported profile live

private theorem finish_local_profile {fast : Bool} {os : System} {base : Addr} {s out : Arm64.State}
    {off count : Nat} (on : ∀ (a : System) (b : Bool), rangeSupported (armFinish a b) off count = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off + 4 * count ≤ 2^64)
    (loaded : (programAt (armFinish os fast) base).CodeLoaded s.mem)
    (run : runRange (armFinish os fast) off count s = some out) (live : out.status = .Running) :
    RoutineLocalSteps (programAt (armFinish os fast) base) s (rangeEvents (armFinish os fast) off count s) out ∧
      (rangeEvents (armFinish os fast) off count s).length = count := by
  exact routine_range_observes pc fits loaded (on os fast) run live

def ProfileFinishBody.localFront {fast os base s out inner key}
    (_ : ProfileFinishBody fast os base s out inner key) :=
  rangeEvents (armFinish os fast) 0x1c 3 s.cpu ++ rangeEvents (armFinish os fast) 0x28 1 (finishInnerArgs s.cpu)

def ProfileFinishBody.localMiddle {fast os base s out inner key}
    (body : ProfileFinishBody fast os base s out inner key) :=
  rangeEvents (armFinish os fast) 0x2c 6 body.afterInner.cpu ++
  rangeEvents (armFinish os fast) 0x44 4 body.header ++
  rangeEvents (armFinish os fast) 0x54 16 body.mask ++
  rangeEvents (armFinish os fast) 0x94 2 body.outerList ++
  rangeEvents (armFinish os fast) 0x9c 1 (finishOuterArgs body.outerList)

theorem finish_profile_local_execution {fast : Bool} {os : System} {base : Addr} {s bodyOut : State}
    {inner : ByteList} {k0 : HmacKeyBlock}
    (body : ProfileFinishBody fast os base s bodyOut inner k0)
    (sp : s.cpu.pc = base + 0x1c#64)
    (helper : (programAt (armFinish os fast) base).CodeLoaded s.cpu.mem)
    (resume : (programAt (armFinish os fast) base).CodeLoaded body.afterInner.cpu.mem) :
    RoutineLocalSteps (programAt (armFinish os fast) base) s.cpu body.localFront
        (profileInnerCall os fast base s.cpu) ∧
      RoutineLocalSteps (programAt (armFinish os fast) base) body.afterInner.cpu body.localMiddle
        (profileOuterCall os fast base body.outerList) ∧
      body.localFront.length + body.localMiddle.length = 33 := by
  have innerLive : (profileInnerCall os fast base s.cpu).status = .Running := by
    have ini := body.innerEntry
    cases fast
    · exact (show CallerEntry _ _ _ _ from ini).running
    · exact (show Crypto.ARM64.SHA.CallerEntry _ _ _ _ _ from ini).running
  have outerLive : (profileOuterCall os fast base body.outerList).status = .Running := by
    have ini := body.outerEntry
    cases fast
    · exact (show CallerEntry _ _ _ _ from ini).running
    · exact (show Crypto.ARM64.SHA.CallerEntry _ _ _ _ _ from ini).running
  obtain ⟨first, na⟩ := finish_local_profile (off := 0x1c) (count := 3)
    (by intro o f; cases o <;> cases f <;> decide +kernel) sp (by decide) helper
    (finish_inner_args os fast s.cpu) (show (finishInnerArgs s.cpu).status = .Running from innerLive)
  have firstPC : (finishInnerArgs s.cpu).pc = base + 0x28#64 := by
    change s.cpu.pc + 12#64 = _
    rw [sp, BitVec.add_assoc]
    rfl
  obtain ⟨bl, nb⟩ := finish_local_profile (off := 0x28) (count := 1)
    (by intro o f; cases o <;> cases f <;> decide +kernel) firstPC (by decide)
    (first.keeps_code helper) (finish_inner_branch os fast base s.cpu sp) innerLive
  have outerListLive : body.outerList.status = .Running := outerLive
  have maskLive := run_range_running_before (by decide +kernel) body.writePad outerListLive
  have headerLive := run_range_running_before (by decide +kernel) body.preparePad maskLive
  obtain ⟨writeHead, nc⟩ := finish_range .header body.innerReturn resume body.writeHeader headerLive
  have headerPC : body.header.pc = base + 0x44#64 := by
    rw [run_range_end (by decide +kernel) (by decide +kernel) body.writeHeader headerLive,
      body.innerReturn, BitVec.add_assoc]
    rfl
  obtain ⟨setMask, nd⟩ := finish_range .mask headerPC (writeHead.keeps_code resume)
    body.preparePad maskLive
  have maskPC : body.mask.pc = base + 0x54#64 := by
    rw [run_range_end (by decide +kernel) (by decide +kernel) body.preparePad maskLive, headerPC, BitVec.add_assoc]
    rfl
  obtain ⟨writePad, ne⟩ := finish_range .pad maskPC
    (setMask.keeps_code (writeHead.keeps_code resume)) body.writePad outerListLive
  have loaded := writePad.keeps_code (setMask.keeps_code (writeHead.keeps_code resume))
  obtain ⟨args, nf⟩ := finish_local_profile (off := 0x94) (count := 2)
    (by intro o f; cases o <;> cases f <;> decide +kernel) body.outerPC (by decide) loaded
    (finish_outer_args os fast body.outerList) (show (finishOuterArgs body.outerList).status = .Running from outerLive)
  have secondPC : (finishOuterArgs body.outerList).pc = base + 0x9c#64 := by
    change body.outerList.pc + 8#64 = _
    rw [body.outerPC, BitVec.add_assoc]
    rfl
  obtain ⟨last, ng⟩ := finish_local_profile (off := 0x9c) (count := 1)
    (by intro o f; cases o <;> cases f <;> decide +kernel) secondPC (by decide)
    (args.keeps_code loaded) (finish_outer_branch os fast base body.outerList body.outerPC) outerLive
  refine ⟨first.append bl, ?_, ?_⟩
  · exact (((writeHead.append setMask).append writePad).append args).append last
  · simp only [ProfileFinishBody.localFront, ProfileFinishBody.localMiddle, List.length_append,
      na, nb, nc, nd, ne, nf, ng]

structure ProfileFinishResult (s out : State) (inner : ByteList) (key : HmacKeyBlock) : Prop where
  pc : out.cpu.pc = s.cpu.readReg64 .lr
  stack : out.cpu.sp = s.cpu.sp
  live : out.cpu.status = .Running
  status : out.cpu.readReg64 .x0 = 0#64
  fpcr : out.fpcr = s.fpcr
  platform : FinishPlatform s.cpu out.cpu
  saved : ∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = s.cpu.readReg64 (savedRegister i.val)
  digest : memoryBytes32 out.cpu.mem (s.cpu.readReg64 .x2) = (hmacFinish inner key).map UInt8.toBitVec

structure FinishLocalWitness (fast : Bool) (os : System) (base : Addr) (s out bodyOut : State)
    (inner : ByteList) (key : HmacKeyBlock)
    (body : ProfileFinishBody fast os base ⟨enteredState s.cpu 224#64, s.fpcr⟩ bodyOut inner key) where
  enter : RoutineLocalSteps (programAt (armFinish os fast) base) s.cpu
    (frameEnterEvents s.cpu.pc s.cpu.sp 224#64) (enteredState s.cpu 224#64)
  invoke : RoutineLocalSteps (programAt (armFinish os fast) base) (enteredState s.cpu 224#64)
    body.localFront (profileInnerCall os fast base (enteredState s.cpu 224#64))
  middle : RoutineLocalSteps (programAt (armFinish os fast) base) body.afterInner.cpu
    body.localMiddle (profileOuterCall os fast base body.outerList)
  leave : RoutineLocalSteps (programAt (armFinish os fast) base) bodyOut.cpu
    (frameReturnEvents (base + 0xa0#64) (s.cpu.sp - 224#64) 224#64 (s.cpu.readReg64 .lr)) out.cpu

def ProfileFinishBody.trace {fast os base} {s bodyOut : State} {inner key}
    (body : ProfileFinishBody fast os base ⟨enteredState s.cpu 224#64, s.fpcr⟩ bodyOut inner key) :=
  ((frameEnterEvents s.cpu.pc s.cpu.sp 224#64 ++ body.localFront) ++ body.innerTrace ++ body.localMiddle ++
    body.outerTrace) ++ frameReturnEvents (base + 0xa0#64) (s.cpu.sp - 224#64) 224#64 (s.cpu.readReg64 .lr)

theorem profile_finish_serial (fast : Bool) (os : System) (base : Addr) (s : State)
    (inner : ByteList) (key : HmacKeyBlock) (extent : Nat) (authority : Authority)
    (caller : ProfileFinishCaller fast os base s.cpu inner key extent authority) :
    ∃ out bodyOut, ∃ body : ProfileFinishBody fast os base ⟨enteredState s.cpu 224#64, s.fpcr⟩ bodyOut inner key,
      Nonempty (FinishLocalWitness fast os base s out bodyOut inner key body) ∧
      FinishSerialSteps fast os base s body.trace out ∧ ProfileFinishResult s out inner key ∧
      (∀ p, ¬ (profileFinishWorkspace fast s.cpu).Contains p → ¬ (finishMac s.cpu).Contains p →
        out.cpu.mem.cells p = s.cpu.mem.cells p) ∧
      body.extent = extent ∧ body.authority = authority ∧
      body.trace.length = 47 + body.innerTrace.length + body.outerTrace.length := by
  obtain ⟨bodyOut, _, prologue, _, body, bodyExtent, bodyAuthority⟩ := profile_finish_start_body fast os base s inner key extent authority caller
  obtain ⟨ready, sameBody⟩ := profile_finish_ready caller body prologue
  rw [← sameBody] at bodyExtent bodyAuthority
  let body := ready.body
  obtain ⟨entry, middle, n1⟩ := finish_profile_local_execution body ready.pc ready.preloaded ready.betweenLoaded
  obtain ⟨out, enter, exit, sp, link, saved, digest, live, memory, status, platform⟩ :=
    body.returned ready.aligned ready.localAligned ready.saveWrite ready.saveRead ready.saveOut
  obtain ⟨epilogue, n2⟩ := finish_range .epilogue body.outerReturn ready.postloaded exit live
  have startPC : s.cpu.pc = base + BitVec.ofNat 64 0 := by simp [caller.pc]
  obtain ⟨start, n0⟩ := finish_range .prologue startPC caller.loaded enter (show (enteredState s.cpu 224#64).status = .Running from caller.live)
  have enterTrace : rangeEvents (armFinish os fast) 0 7 s.cpu = frameEnterEvents s.cpu.pc s.cpu.sp 224#64 := by
    simpa only [rangeEvents, finish_local_decode os fast .prologue, finish_enter_decoded, Option.getD_some] using
      save_code_events s.cpu 224#64 ready.aligned ready.localAligned ready.saveWrite
  have bodySP : bodyOut.cpu.sp = s.cpu.sp - 224#64 := body.sp
  have bodyAlign : bodyOut.cpu.spAligned = true := by simp [Arm64.State.spAligned, bodySP, ready.localAligned]
  have ldLink : bodyOut.cpu.mem.read64 (bodyOut.cpu.sp + 8#64) = s.cpu.readReg64 .lr := by
    have canonical : runRange finish 0xa0 7 bodyOut.cpu = some (restoreState bodyOut.cpu 224#64) :=
      (returns bodyOut.cpu bodyAlign ready.saveRead).2.2
    have eq := Option.some.inj (canonical.symm.trans exit)
    rw [← eq] at link
    exact link
  have exitTrace : rangeEvents (armFinish os fast) 0xa0 7 bodyOut.cpu =
      frameReturnEvents (base + 0xa0#64) (s.cpu.sp - 224#64) 224#64 (s.cpu.readReg64 .lr) := by
    rw [← body.outerReturn, ← bodySP, ← ldLink]
    simpa only [rangeEvents, finish_local_decode os fast .epilogue, finish_return_decoded, Option.getD_some] using
      restore_code_events bodyOut.cpu 224#64 bodyAlign ready.saveRead
  rw [enterTrace] at start n0
  rw [exitTrace] at epilogue n2
  have frontSteps := start.append entry
  let final : State := ⟨out, bodyOut.fpcr⟩
  have path : FinishSerialSteps fast os base s body.trace final := by
    exact ((((FinishSerialSteps.localSteps frontSteps).append (.sha (message := inner) body.innerRun)).append
      (.localSteps middle)).append (.sha (message := hmacOuter key (sha256 inner).2) body.outerRun)).append
      (.localSteps epilogue)
  refine ⟨final, bodyOut, body, ⟨⟨start, entry, middle, epilogue⟩⟩, path,
    ⟨link, sp, live, status, path.fpcr_eq,
      (finish_exit_platform platform).trans (body.platform.trans (finish_entry_platform s.cpu)), saved, digest⟩,
    fun p frame mac => (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans (ready.frame p frame mac),
    bodyExtent, bodyAuthority, ?_⟩
  simp only [ProfileFinishBody.trace, List.length_append]
  omega

end Crypto.HMACSHA256.ARM64
