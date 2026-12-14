import Proofs.HKDFSHA256.X86ExpandProfilePath
import Proofs.HKDFSHA256.X86ExpandBlockTrace

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.X86_64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

structure ProfileInvocation (fast : Bool) (os : System) (base : Val) where
  state : Cpu
  buffers : ExpandBuffers
  prk : ByteList
  info : ByteList
  length : Nat
  authority : Authority
  caller : ProfileExpandCaller fast os base authority state buffers prk info length

def ProfileInvocation.Public {fast os base} (a b : ProfileInvocation fast os base) : Prop :=
  ExpandPublic a.buffers b.buffers a.prk a.info b.prk b.info a.length b.length ∧
    a.state.regs.get .rsp = b.state.regs.get .rsp ∧
    a.state.mem.readSize .q (a.state.regs.get .rsp) = b.state.mem.readSize .q (b.state.regs.get .rsp)

abbrev ProfileInvocation.Path {fast os base} (a : ProfileInvocation fast os base) :=
  ExpandProfilePath fast os base a.authority a.state a.buffers

abbrev ProfileInvocation.scope {fast os base} (a : ProfileInvocation fast os base) :=
  expandProfileScope fast os base a.buffers a.state

abbrev ProfileInvocation.status {fast os base} (a : ProfileInvocation fast os base) :=
  expandStatus a.buffers a.prk a.info a.length

abbrev ProfileInvocation.Result {fast os base} (a : ProfileInvocation fast os base) (out : Cpu) :=
  ExpandResult a.buffers a.state out a.prk a.info a.length (fun _ => True)

structure ProfileSeedTrace {fast os base} (a : ProfileInvocation fast os base) (trace : List Event) where
  checked : Cpu
  keyed : Cpu
  copied : Cpu
  keyObs : List Event
  copyObs : List Event
  seedObs : List Event
  preflight : Preflight base a.buffers a.state checked a.prk a.info a.length
  keyPath : EntryKeyPath fast os (routineAddress base key) (expandKeyState base checked)
    a.prk a.buffers.prk.bytes a.authority keyObs keyed
  keyResult : KeyResult base a.buffers a.state keyed a.prk a.info a.length
  copyResult : InfoResult base a.buffers a.state copied a.prk a.info a.length
  copyShape : copyObs = rangeEvents infoCode keyed ++ copyEvents (routineAddress base expand + 0x80#64)
    (a.buffers.info.base + BitVec.ofNat 64 a.info.offset) (a.buffers.scratch.base + 128#64) a.info.bytes.size
  seedShape : seedObs = rangeEvents seedHeaderCode copied ++ rangeEvents seedCounterCode (seedHeaderState copied)
  traceShape : trace = (((preflightEvents base a.buffers (a.state.regs.get .rsp) a.info.bytes.size a.length ++
    rangeEvents keyCallCode checked) ++ keyObs) ++ copyObs) ++ seedObs

theorem ProfileInvocation.seed {fast os base} (a : ProfileInvocation fast os base) (ok : a.status = 0) :
    ∃ head trace, a.Path a.state trace head ∧
      LoopInvariant base a.buffers a.state head a.prk a.info a.length 0 ∧ Nonempty (ProfileSeedTrace a trace) := by
  let c := a.caller
  let l := c.localMemory
  let room := expand_room_of_status ok
  obtain ⟨checked, before, front, _, pre, shape⟩ := l.preflight_with_events
  have read := front.keeps_routine expand c.loaded (fun j hj => (l.text j hj).2.2)
  obtain ⟨keyed, keyObs, push, keyPath, keyScope, keyFrame, result⟩ := c.normalize_key read pre ok
  have path : a.Path a.state _ keyed :=
    ((ExpandProfilePath.localSteps front).append (.localSteps push)).append (.keyCall keyPath keyScope keyFrame)
  obtain ⟨copy, copyObs, copyRun, copyShape, copyResult⟩ :=
    l.copy_info room.scratch (path.image c) (.nil _) result
  let through := path.append (.localSteps copyRun)
  obtain ⟨head, seedObs, seedRun, inv, seedShape⟩ := l.seed_loop room (through.image c) (.nil _) copyResult
  exact ⟨head, _, through.append (.localSteps seedRun), inv, ⟨⟨checked, keyed, copy, keyObs, copyObs, seedObs,
    pre, keyPath, result, copyResult, copyShape, seedShape, by rw [shape]⟩⟩⟩

structure ProfileBlockTrace {fast os base} (a : ProfileInvocation fast os base) (head : Cpu) (i : Nat)
    (trace : List Event) where
  message : Cpu
  ready : Cpu
  after : Cpu
  inputObs : List Event
  copyObs : List Event
  inputTrace : InnerTrace base a.buffers a.state head a.info i inputObs
  formatted : MessageReady base a.buffers a.state head message a.prk a.info i
  digest : DigestReady base a.buffers a.state head ready a.prk a.info a.length i
  copyTrace : OutputTrace base a.buffers a.state ready a.length i copyObs
  body : ProfileFinishBody fast os (routineAddress base finish) (enteredFrame .finish (expandFinishState base message))
    after (hkdfBlockInner a.prk a.info i a.buffers.scratch.bytes) (hmacKey a.prk) (a.buffers.scratch.bytes - 8) a.authority
  traceShape : trace = ((inputObs ++ rangeEvents finishCallCode message) ++
    (finishProfileFront fast os (routineAddress base finish) (expandFinishState base message) ++ body.innerEvents ++
      finishProfileMiddle fast os (routineAddress base finish) (expandFinishState base message) ++ body.outerEvents ++
      finishProfileTail (routineAddress base finish) (expandFinishState base message))) ++ copyObs

theorem ProfileInvocation.block {fast os base} (a : ProfileInvocation fast os base)
    (room : ExpandRoom a.buffers a.info a.length) {head preceding}
    (path : a.Path a.state preceding head) {i}
    (inv : LoopInvariant base a.buffers a.state head a.prk a.info a.length i) (more : i < hkdfBlockCount a.length) :
    ∃ next events, a.Path head events next ∧
      LoopInvariant base a.buffers a.state next a.prk a.info a.length (i + 1) ∧
      Nonempty (ProfileBlockTrace a head i events) := by
  let c := a.caller
  let l := c.localMemory
  obtain ⟨message, inputObs, write, formatted, inputTrace⟩ :=
    l.write_inner room (path.image c) (.nil _) inv more
  let mid := path.append (.localSteps write)
  obtain ⟨digest, after, nested, call, caller, callee, scope, frame, result⟩ :=
    c.finish_block room (mid.image c) (mid.code c) inv formatted
  let segment := ((ExpandProfilePath.localSteps write).append (.localSteps call)).append
    (.finishCall nested callee caller scope frame)
  let through := path.append segment
  obtain ⟨next, copyObs, copy, _, nextInv, ⟨copyTrace⟩⟩ :=
    l.copy_output room (through.image c) (.nil _) inv result more
  exact ⟨next, _, segment.append (.localSteps copy), nextInv,
    ⟨⟨message, digest, after, inputObs, copyObs, inputTrace, formatted, result, copyTrace, nested, rfl⟩⟩⟩

inductive ProfileLoopTrace {fast os base} (a : ProfileInvocation fast os base) : Nat → List Event → Prop where
  | seed {trace} (start : ProfileSeedTrace a trace) : ProfileLoopTrace a 0 trace
  | step {head i front back} (prev : ProfileLoopTrace a i front)
      (inv : LoopInvariant base a.buffers a.state head a.prk a.info a.length i)
      (body : ProfileBlockTrace a head i back) : ProfileLoopTrace a (i + 1) (front ++ back)

inductive ProfileObserved {fast os base} (a : ProfileInvocation fast os base) : List Event → Prop where
  | failure (failed : a.status ≠ 0) : ProfileObserved a
      (preflightEvents base a.buffers (a.state.regs.get .rsp) a.info.bytes.size a.length ++
        frameReturnEvents .hkdfExpand (routineAddress base expand + 0x1d0#64) (localStack a.state))
  | success {head front} (ok : a.status = 0)
      (body : ProfileLoopTrace a (hkdfBlockCount a.length) front)
      (inv : LoopInvariant base a.buffers a.state head a.prk a.info a.length (hkdfBlockCount a.length)) :
      ProfileObserved a (front ++ ((rangeEvents loopCode head ++ rangeEvents successCode (loopState head)) ++
        frameReturnEvents .hkdfExpand (routineAddress base expand + 0x1d0#64) (localStack a.state)))

theorem ProfileInvocation.observed {fast os base} (a : ProfileInvocation fast os base) :
    ∃ out trace, a.Path a.state trace out ∧ a.Result out ∧ ProfileObserved a trace := by
  let l := a.caller.localMemory
  by_cases ok : a.status = 0
  · have room := expand_room_of_status ok
    obtain ⟨head, _, seed, fields, ⟨shape⟩⟩ := a.seed ok
    have recur (i : Nat) (within : i ≤ hkdfBlockCount a.length) :
        ∃ atHead trace, a.Path a.state trace atHead ∧
          LoopInvariant base a.buffers a.state atHead a.prk a.info a.length i ∧ ProfileLoopTrace a i trace := by
      induction i with
      | zero => exact ⟨head, _, seed, fields, .seed shape⟩
      | succ i ih =>
        obtain ⟨mid, _, front, inv, prev⟩ := ih (by omega)
        obtain ⟨next, _, step, out, ⟨body⟩⟩ := a.block room front inv (by omega)
        exact ⟨next, _, front.append step, out, .step prev inv body⟩
    obtain ⟨head, _, preceding, inv, loop⟩ := recur _ (Nat.le_refl _)
    have link (p : Val) (h : (returnSlot a.state).Contains p) :
        head.mem.read p = a.state.mem.read p := preceding.frame p (fun w => l.noWriteReturn p h ⟨by
          rcases w with h | h | h
          · exact a.caller.writableScratch p h
          · exact a.caller.writableOutput p h
          · exact a.caller.writableStack p h.1 h.2, w⟩)
    obtain ⟨out, _, tail, _, done, shape⟩ :=
      l.leave_loop room (preceding.image a.caller) (.nil _) inv link ok
    exact ⟨out, _, preceding.append (.localSteps tail), done, shape.symm ▸ .success ok loop inv⟩
  · obtain ⟨out, _, path, _, result, shape⟩ := l.failure_with_events ok
    exact ⟨out, _, .localSteps path, result, shape.symm ▸ .failure ok⟩

end Crypto.HKDFSHA256.X86_64
