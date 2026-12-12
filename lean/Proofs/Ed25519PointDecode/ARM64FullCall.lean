import Proofs.Ed25519PointDecode.ARM64Body
import Proofs.BlsFp12Mul.ARMView

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open PointEncode (Encoding)
open Crypto.ARM64.Imported (runDecoded InstructionObservation CPUProjection GlobalTail)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid)
open Crypto.Poly1305.ARM64 (callerLeave run_append)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word read64_eq_of_cells)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped)
open Crypto.ChaCha20.ARM64 (execute)

theorem savedAddress {s out : State} (sp : out.sp = (frameArea s).base) (n : Nat) :
    out.sp + 352#64 + BitVec.ofNat 64 n = (savedArea s).base + BitVec.ofNat 64 n := by
  rw [sp]
  unfold frameArea savedArea
  bv_omega

theorem DecoderBody.savedWord {base : BitVec 64} {s out : FramedCPU} {events : List InstructionObservation}
    {outcome : Option (Encoding × Encoding × Encoding × Encoding)}
    (body : DecoderBody base s out events outcome) (g : CallerGeometry base s.cpu)
    (i : Fin 12) :
    out.cpu.mem.read64 (out.cpu.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.cpu.readReg64 (savedRegister i.val) := by
  rw [savedAddress body.sp]
  have valid : (savedArea s.cpu).Valid := by
    rw [saveSlice]
    exact slice_valid g.storage (by decide : 608 + 96 ≤ 704) (by decide)
  have same : out.cpu.mem.read64 ((savedArea s.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (savedFrame s.cpu).mem.read64 ((savedArea s.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact body.saved _ (regionMember _ valid _ (by
      change 8 * i.val + j.val < 96
      have := i.isLt
      have := j.isLt
      omega))
  rw [same, (savedFrame_shape s.cpu g.range).2.2.2.2, frameMem]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem DecoderBody.exitGrants {base : BitVec 64} {s out : FramedCPU} {events : List InstructionObservation}
    {outcome : Option (Encoding × Encoding × Encoding × Encoding)}
    (body : DecoderBody base s out events outcome) (g : CallerGeometry base s.cpu) :
    (((out.cpu.sp + 352#64) &&& 15#64) == 0#64) = true ∧
    ∀ i : Fin 12, out.cpu.mem.canRead (out.cpu.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  refine ⟨?_, ?_⟩
  · have addr := savedAddress (out := out.cpu) body.sp 0
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at addr
    rw [addr, savedArea, g.range.frameAligned]
    rfl
  · intro i
    rw [savedAddress body.sp]
    exact Crypto.Ed25519.PointDouble.ARM64.keepsRead body.native _ _ (g.range.saveRead i)

def instructionBound : Nat := bodyInstructionBound + 16

open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents)
open Crypto.ARM64.Imported (instructionObservation)

def returnEvents (base frame link : BitVec 64) : List InstructionObservation :=
  ⟨base + 716#64, base + 720#64, frame, frame + 352#64, []⟩ ::
    frameReturnEvents (base + 720#64) (frame + 352#64) 96#64 link

def SuccessOrRejectTrace (base : BitVec 64) (s : State) (ok : Bool)
    (events : List InstructionObservation) : Prop :=
  let frame := (frameArea s).base
  let leave := returnEvents base frame (s.readReg64 .lr)
  if ok then
    ∃ status, (control .status).Trace base frame status ∧ events = status ++ leave
  else events = ⟨base + 712#64, base + 716#64, frame, frame, []⟩ :: leave

structure ReturnedTrace (base : BitVec 64) (s : FramedCPU) (ok : Bool)
    (events : List InstructionObservation) : Prop where
  parts : ∃ a b, BodyTrace base s a ∧ SuccessOrRejectTrace base s.cpu ok b ∧ events = a ++ b

theorem ReturnedTrace.paired {base : BitVec 64} {s t : FramedCPU} {a b : List InstructionObservation}
    {ok : Bool} (first : ReturnedTrace base s ok a) (second : ReturnedTrace base t ok b)
    (g : RangeInvocation s.cpu) (h : RangeInvocation t.cpu)
    (pc : s.cpu.pc = t.cpu.pc) (sp : s.cpu.sp = t.cpu.sp)
    (src : s.cpu.readReg64 .x0 = t.cpu.readReg64 .x0) (dst : s.cpu.readReg64 .x1 = t.cpu.readReg64 .x1)
    (bytes : canonicalInteger s.cpu = canonicalInteger t.cpu)
    (link : s.cpu.readReg64 .lr = t.cpu.readReg64 .lr) : a = b := by
  obtain ⟨c, d, body, endRun, eq⟩ := first.parts
  obtain ⟨e, f, body', endRun', eq'⟩ := second.parts
  rw [eq, eq', body.paired body' g h pc sp src dst bytes]
  congr 1
  have frame : (frameArea s.cpu).base = (frameArea t.cpu).base := by simp only [frameArea, sp]
  cases ok
  · simp only [SuccessOrRejectTrace, Bool.false_eq_true, if_false] at endRun endRun'
    rw [endRun, endRun', frame, link]
  · obtain ⟨a, status, all⟩ := endRun
    obtain ⟨b, status', all'⟩ := endRun'
    rw [← frame] at status'
    rw [all, all', ControlTrace.paired status status', frame, link]

private theorem returned_observations (base frame link : BitVec 64) (s : State)
    (pc : s.pc = base + 716#64) (sp : s.sp = frame)
    (saved : s.mem.read64 (s.sp + 352#64 + 8#64) = link)
    (aligned : (((s.sp + 352#64) &&& 15#64) == 0#64) = true)
    (reads : ∀ i : Fin 12, s.mem.canRead (s.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerLeave 352#12) s = returnEvents base frame link := by
  rw [exit_observations s aligned reads, saved, pc, sp, returnEvents, BitVec.add_assoc]
  rfl

structure DecoderReturned (base : BitVec 64) (s out : FramedCPU) (events : List InstructionObservation)
    (outcome : Option (Encoding × Encoding × Encoding × Encoding)) : Prop where
  count : events.length ≤ instructionBound
  native : LinkedExecution (imageAt base) s.cpu events out.cpu
  observed : ReturnedTrace base s outcome.isSome events
  fpcr : out.fpcr = s.fpcr
  live : out.cpu.status = .Running
  pc : out.cpu.pc = s.cpu.readReg64 .lr
  sp : out.cpu.sp = s.cpu.sp
  restored : ∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = s.cpu.readReg64 (savedRegister i.val)
  status : out.cpu.readReg64 .x0 = if outcome.isSome then 0#64 else 5#64
  point : ∀ x y z t, outcome = some (x, y, z, t) →
    fieldAt out.cpu (s.cpu.readReg64 .x1) = x ∧ fieldAt out.cpu (s.cpu.readReg64 .x1 + 32#64) = y ∧
    fieldAt out.cpu (s.cpu.readReg64 .x1 + 64#64) = z ∧ fieldAt out.cpu (s.cpu.readReg64 .x1 + 96#64) = t
  keeps : ∀ p, ¬(storageArea s.cpu).Contains p →
    (outcome.isNone ∨ ¬(callerOutput s.cpu).Contains p) → out.cpu.mem.cells p = s.cpu.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem DecoderBody.returnToCaller {base : BitVec 64} {s out : FramedCPU} {front : List InstructionObservation}
    {outcome : Option (Encoding × Encoding × Encoding × Encoding)}
    (body : DecoderBody base s out front outcome) (g : CallerGeometry base s.cpu) :
    ∃ final events, DecoderReturned base s final events outcome := by
  have ready := body.exitGrants g
  have loaded := body.native.keeps_code g.fields.wrapper
  have restoredPC : out.cpu.mem.read64 (out.cpu.sp + 352#64 + 8#64) = s.cpu.readReg64 .lr :=
    body.savedWord g 1
  have entrySP : out.cpu.sp + 448#64 = s.cpu.sp := by
    rw [body.sp]
    unfold frameArea
    bv_omega
  cases outcome with
  | none =>
    obtain ⟨back, replay⟩ := rejectReturn_framed base out body.result body.live loaded ready.1 ready.2
    obtain ⟨pc, mem, live, x0, sp, restored⟩ := rejectReturn_effect out.cpu ready.1 ready.2
    let rejected := execute rejectStatus out.cpu
    have atReject : out.cpu.pc = base + 712#64 := body.result
    have rejectNext : rejected.pc = base + 716#64 := by
      change out.cpu.pc + 4#64 = _
      rw [atReject, BitVec.add_assoc]; rfl
    have backObserved : SuccessOrRejectTrace base s.cpu false back := by
      rw [replay.toReplay.decoded_events]
      change instructionObservation rejectStatus out.cpu :: decodedEvents (callerLeave 352#12) rejected = _
      rw [returned_observations base _ _ rejected rejectNext body.sp restoredPC ready.1 ready.2]
      change (⟨out.cpu.pc, rejected.pc, out.cpu.sp, rejected.sp, []⟩ : InstructionObservation) :: _ = _
      rw [atReject, rejectNext, body.sp, show rejected.sp = out.cpu.sp from rfl, body.sp]
    refine ⟨_, front ++ back, ?_, body.native.append (replay.toLinked (images := imageAt base) (tag := .decoder)),
      ⟨front, back, body.observed, backObserved, rfl⟩, replay.frames.trans body.fpcr, live.trans body.live, pc.trans restoredPC, sp.trans entrySP,
      fun i => (restored i).trans (body.savedWord g i), x0, (fun _ _ _ _ impossible => nomatch impossible),
      fun p stack output => (congrArg (·.cells p) mem).trans (body.keeps p stack output)⟩
    have known := body.count
    rw [List.length_append, replay.count]
    unfold instructionBound
    have count : (rejectStatus :: callerLeave 352#12).length ≤ 16 := by decide +kernel
    exact Nat.add_le_add known count
  | some coords =>
    rcases coords with ⟨x, y, z, t⟩
    let edge : FramedCPU := ⟨runDecoded success out.cpu, out.fpcr⟩
    obtain ⟨back, setStatus⟩ := success_framed base out body.result.1 body.live loaded
    have setNative := setStatus.toLinked (images := imageAt base) (tag := .decoder)
    have successEffects := success_effect out.cpu
    have site : edge.cpu.pc = base + 716#64 := by
      rw [show edge.cpu.pc = _ from successEffects.1, body.result.1, BitVec.add_assoc]
      exact congrArg (fun x => base + x) (by decide +kernel : 704#64 + 12#64 = 716#64)
    have edgeMem : edge.cpu.mem = out.cpu.mem := successEffects.2.1
    have edgeSP : edge.cpu.sp = out.cpu.sp := successEffects.2.2.1
    have edgeAlign : (((edge.cpu.sp + 352#64) &&& 15#64) == 0#64) = true := by rw [edgeSP]; exact ready.1
    have edgeRead (i : Fin 12) : edge.cpu.mem.canRead (edge.cpu.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [edgeMem, edgeSP]
      exact ready.2 i
    obtain ⟨last, exit⟩ := callerLeave_framed base edge site (successEffects.2.2.2.1.trans body.live)
      (setNative.keeps_code loaded) edgeAlign edgeRead
    obtain ⟨pc, mem, live, x0, sp, restored⟩ := successfulReturn_effect out.cpu ready.1 ready.2
    let final : FramedCPU := ⟨runDecoded (success ++ callerLeave 352#12) out.cpu, out.fpcr⟩
    have finalNative : LinkedExecution (imageAt base) edge.cpu last final.cpu := by
      unfold final
      rw [run_append]
      exact exit.toLinked (images := imageAt base) (tag := .decoder)
    have edgeSaved : edge.cpu.mem.read64 (edge.cpu.sp + 352#64 + 8#64) = s.cpu.readReg64 .lr := by
      rw [edgeMem, edgeSP, restoredPC]
    have completed : SuccessOrRejectTrace base s.cpu true (back ++ last) := by
      refine ⟨back, controlTrace .status rfl rfl (by simpa only [Control.code, Control.front,
        Control.branch, Option.toList_none, List.append_nil] using setStatus) body.result.1 body.sp, ?_⟩
      rw [exit.toReplay.decoded_events, returned_observations base _ _ edge.cpu site
        (edgeSP.trans body.sp) edgeSaved edgeAlign edgeRead]
    refine ⟨final, _, ?_, (body.native.append setNative).append finalNative,
      ⟨front, back ++ last, body.observed, completed, List.append_assoc ..⟩, body.fpcr, live.trans body.live,
      pc.trans restoredPC, sp.trans entrySP, fun i => (restored i).trans (body.savedWord g i), x0, ?_, ?_⟩
    · have known := body.count
      have e : back.length = 2 := setStatus.count
      have r : last.length ≤ 13 := exit.count.le.trans (by decide +kernel)
      simp only [List.length_append, instructionBound]
      omega
    · intro x' y' z' t' same
      cases same
      have stable : final.cpu.mem = out.cpu.mem := mem
      simp only [fieldAt_memory stable]
      exact body.result.2
    · intro p stack output
      exact (congrArg (·.cells p) mem).trans (body.keeps p stack output)

end Crypto.Ed25519.PointDecode.ARM64
