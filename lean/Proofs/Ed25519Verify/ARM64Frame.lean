import Proofs.Ed25519Verify.ARM64Code
import Proofs.Ed25519PublicKey.ARM64CallerSaveTrace

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (enter_caller leave_caller callerEnter callerLeave fragment_replay
  reserveLocals releaseLocals Replay)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem restoreState restoreRegs decodedEvents
  savedRegister restored_register)

def save := callerEnter 608#12
def restore := callerLeave 608#12

def entered (s : State) := runDecoded save s

theorem entry_effect (s : State) (aligned : s.spAligned = true)
    (body : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (entered s).sp = s.sp - 704#64 ∧ (entered s).pc = s.pc + 32#64 ∧
      (entered s).status = s.status ∧ (entered s).mem = frameMem s 96#64 ∧
      ∀ r, (entered s).readReg64 r = if r = .sp then s.sp - 704#64 else if r = .fp then s.sp - 96#64 else s.readReg64 r := by
  have effect : entered s = reserveLocals (enteredState s 96#64) 608#12 :=
    enter_caller _ _ aligned body writes
  rw [effect]
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · change s.sp - 96#64 - 608#64 = _
    rw [BitVec.sub_sub]
    rfl
  · change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  · intro r
    cases r <;> simp [reserveLocals, enteredState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, State.setPC, State.setMem, State.advancePC, BitVec.sub_sub]
    split <;> simp_all

private theorem replayEvents {p s out code events} (path : Replay p s code events out) :
    events = decodedEvents code s := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => simp only [decodedEvents, ih, Crypto.ChaCha20.ARM64.execute]

theorem entry_trace_pair {base : BitVec 64} {s t : State}
    (pcS : s.pc = base) (pcT : t.pc = base) (sameSP : s.sp = t.sp)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : (program base).CodeLoaded s.mem) (codeT : (program base).CodeLoaded t.mem)
    (alignedS : s.spAligned = true) (alignedT : t.spAligned = true)
    (bodyS : (s.sp - 96#64) &&& 15#64 = 0#64) (bodyT : (t.sp - 96#64) &&& 15#64 = 0#64)
    (writeS : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writeT : ∀ i : Fin 12, t.mem.canWrite (t.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, Replay (program base) s save events (entered s) ∧
      Replay (program base) t save events (entered t) ∧ events.length = 8 := by
  have readyS := (entry_effect s alignedS bodyS writeS).2.2.1.trans liveS
  have readyT := (entry_effect t alignedT bodyT writeT).2.2.1.trans liveT
  obtain ⟨eventsS, runS⟩ := fragment_replay frame_decodes.1 (by simpa using pcS) codeS readyS
  obtain ⟨eventsT, runT⟩ := fragment_replay frame_decodes.1 (by simpa using pcT) codeT readyT
  have matched := Crypto.Ed25519.PublicKey.ARM64.callerEnter_tracePublic 608#12
    (pcS.trans pcT.symm) sameSP alignedS alignedT bodyS bodyT writeS writeT
  have same : eventsS = eventsT := by rw [replayEvents runS, replayEvents runT]; exact matched
  exact ⟨eventsS, runS, same ▸ runT, runS.event_count⟩


structure SavedFrame (root ready : State) : Prop where
  stack : ready.sp = root.sp - 704#64
  aligned : ((ready.sp + 608#64) &&& 15#64 == 0#64) = true
  readable : ∀ i : Fin 12, ready.mem.canRead (ready.sp + 608#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  slots : ∀ i : Fin 12, ready.mem.read64 (ready.sp + 608#64 + BitVec.ofNat 64 (8 * i.val)) =
    root.readReg64 (savedRegister i.val)

structure RestoredFrame (root ready out : State) : Prop where
  stack : out.sp = root.sp
  link : out.pc = root.readReg64 .lr
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = root.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = ready.readReg64 .x18
  vectors : out.vregs = ready.vregs
  statusWord : out.readReg64 .x0 = ready.readReg64 .x0
  status : out.status = ready.status
  memory : out.mem = ready.mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem return_effect (root ready : State) (frame : SavedFrame root ready) :
    RestoredFrame root ready (runDecoded restore ready) := by
  let released := releaseLocals ready 608#12
  have actual : runDecoded restore ready = restoreState released 96#64 :=
    leave_caller ready 608#12 frame.aligned frame.readable
  have releaseSP : released.sp = ready.sp + 608#64 := rfl
  have releaseMem : released.mem = ready.mem := rfl
  rw [actual]
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, rfl, rfl⟩
  · change released.sp + 96#64 = root.sp
    rw [releaseSP, frame.stack, BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  · change released.mem.read64 (released.sp + 8#64) = root.readReg64 .lr
    rw [releaseMem, releaseSP]
    exact frame.slots ⟨1, by decide⟩
  · intro i
    rw [restored_register, releaseMem, releaseSP]
    exact frame.slots i
  all_goals
    rfl

theorem return_replay {base : BitVec 64} {root ready : State}
    (pc : ready.pc = base + 384#64) (live : ready.status = .Running)
    (code : (program base).CodeLoaded ready.mem) (frame : SavedFrame root ready) :
    ∃ events, Replay (program base) ready restore events (runDecoded restore ready) ∧
      events.length = 8 ∧ RestoredFrame root ready (runDecoded restore ready) := by
  have restored := return_effect root ready frame
  obtain ⟨events, run⟩ := fragment_replay frame_decodes.2 pc code (restored.status.trans live)
  exact ⟨events, run, run.event_count, restored⟩

end Crypto.Ed25519.Verify.ARM64
