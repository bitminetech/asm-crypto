import Proofs.BlsFp2Sub.X86Grants

namespace Crypto.BlsFp2Sub.X86_64

open Crypto.BlsFp2Add.X86_64 (args callOffset enter keepPointers)
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (Replay fragment_replay)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFpSub.X86_64 (path)

structure Trace where
  prelude : List Event
  lowEvent : Event
  lower : List Event
  middle : List Event
  highEvent : Event
  upper : List Event
  epilogue : List Event

def Trace.events (t : Trace) : List Event :=
  t.prelude ++ [t.lowEvent] ++ t.lower ++ t.middle ++ [t.highEvent] ++ t.upper ++ t.epilogue

structure Routes (s : Cpu) (a : Authority) (t : Trace) : Prop where
  enter : Replay x86Instructions s.rip a s enter t.prelude (lowerSetup s)
  callLow : t.lowEvent = callEvent false (lowerSetup s)
  first : Crypto.BlsFpSub.X86_64.Replay Crypto.BlsFpSub.x86Instructions (calleeAddr s.rip) a (lowCall s) fpCode t.lower (lowReturn s)
  prepare : Replay x86Instructions s.rip a (lowReturn s) (args true) t.middle (upperSetup s)
  callHigh : t.highEvent = callEvent true (upperSetup s)
  last : Crypto.BlsFpSub.X86_64.Replay Crypto.BlsFpSub.x86Instructions (calleeAddr s.rip) a (highCall s) fpCode t.upper (highReturn s)
  leave : Replay x86Instructions s.rip a (highReturn s) (returnCode 8#64 4) t.epilogue (fullRun s)


private theorem Path.solo {start curr out : Cpu} {a : Authority} {ops : List Instr}
    {events : List Event} (image : Image) (segment : Crypto.X86_64.FieldReplay.Replay image.decoder image.bytes (image.address start) a curr ops events out) :
    Path start a curr events out := by
  rw [← List.append_nil events]
  exact .segment image segment (.nil _)

private def wrapperShape (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

private theorem wrapper_replay {s t : Cpu} {ops : List Instr} {events : List Event}
    {base : Val} {a : Authority} (h : Replay x86Instructions base a s ops events t)
    (checked : ops.all wrapperShape = true) :
    Crypto.X86_64.FieldReplay.Replay Image.wrapper.decoder x86Instructions base a s ops events t := by
  induction h with
  | nil => exact .nil _
  | @step s t i tail events data live fetch form observe grants _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have access : Crypto.BlsFpNeg.X86_64.localAccesses s i =
        Crypto.P256.ModAdd.X86_64.dataAccesses s i := by
      rcases i with ⟨op, len⟩
      cases op <;> simp [wrapperShape] at checked
      all_goals rfl
    have localForm : Crypto.BlsFpNeg.X86_64.LocalForm i := by
      cases form with
      | scalar scalar => exact .scalar scalar
      | select _ _ _ _ _ same => simp [same, wrapperShape] at checked
      | selectRegister _ _ _ _ same => simp [same, wrapperShape] at checked
    exact .step live fetch localForm (access.trans observe) grants (ih checked.2)

private theorem wrapper_fragment {start curr next : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (mapped : Placed start curr a)
    (checked : Crypto.P256.ModAdd.X86_64.checkFragment x86Instructions off ops = true)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 off)
    (allowed : Crypto.P256.ModAdd.X86_64.DataGrants a ops curr)
    (scalar : ops.all wrapperShape = true)
    (value : execute ops curr = next) (live : next.ms = none) :
    ∃ events, Replay x86Instructions start.rip a curr ops events next ∧ Path start a curr events next := by
  obtain ⟨events, segment⟩ := fragment_replay (s := curr) checked pc (mapped.image .wrapper)
    (mapped.code .wrapper) allowed (value.symm ▸ live)
  rw [value] at segment
  exact ⟨events, segment, Path.solo .wrapper (wrapper_replay segment scalar)⟩

private theorem leaf_fragment {start curr next : Cpu} {a : Authority} (mapped : Placed start curr a)
    (pc : curr.rip = calleeAddr start.rip) (live : curr.ms = none)
    (grants : Crypto.BlsFpSub.X86_64.Grants (calleeAddr start.rip) a 0 curr)
    (value : execute fpCode curr = next) :
    ∃ events, Crypto.BlsFpSub.X86_64.Replay Crypto.BlsFpSub.x86Instructions (calleeAddr start.rip) a curr fpCode events next ∧
      Path start a curr events next := by
  obtain ⟨events, segment⟩ := path (s := curr) pc (mapped.image .coefficient) live grants (mapped.code .coefficient).separate
  rw [value] at segment
  exact ⟨events, segment, Path.solo .coefficient segment⟩

private theorem dispatch_path {s curr next : Cpu} {a : Authority} (boundary : Boundary s)
    (mapped : Placed s curr a) (allowed : Grants s a) (high : Bool)
    (pc : curr.rip = s.rip + BitVec.ofNat 64 (callOffset high)) (live : curr.ms = none)
    (sp : curr.regs.get .rsp = s.regs.get .rsp - 56#64)
    (value : called s.rip high curr = next) :
    Path s a curr [callEvent high curr] next := by
  rw [← value]
  exact .call high live (fetch_loaded (mapped.image .wrapper) pc (call_cert high).2 (call_cert high).1)
    pc boundary.target (call_grants boundary allowed mapped high pc sp) (.nil _)

private theorem fixed_enter (s : Cpu) : execute enter s = lowerSetup s := rfl
private theorem fixed_low_call (s : Cpu) : called s.rip false (lowerSetup s) = lowCall s := rfl
private theorem fixed_low_pc (s : Cpu) : (lowCall s).rip = calleeAddr s.rip := rfl
private theorem fixed_low (s : Cpu) : execute fpCode (lowCall s) = lowReturn s := rfl
private theorem fixed_middle (s : Cpu) : execute (args true) (lowReturn s) = upperSetup s := rfl
private theorem fixed_high_call (s : Cpu) : called s.rip true (upperSetup s) = highCall s := rfl
private theorem fixed_high_pc (s : Cpu) : (highCall s).rip = calleeAddr s.rip := rfl
private theorem fixed_high (s : Cpu) : execute fpCode (highCall s) = highReturn s := rfl
private theorem fixed_exit (s : Cpu) : execute (returnCode 8#64 4) (highReturn s) = fullRun s := rfl

private theorem lower_grants {s : Cpu} {a : Authority} (b : Boundary s)
    (allowed : Grants s a) (mapped : Placed s (lowCall s) a) :
    Crypto.BlsFpSub.X86_64.Grants (calleeAddr s.rip) a 0 (lowCall s) := by
  have setup := lower_setup s b.live
  have zero : argOffset false = 0#64 := rfl
  apply leaf_grants b allowed mapped false _ _ _ (low_stack s b)
  · rw [zero, BitVec.add_zero]
    exact (called_reg s.rip false (lowerSetup s) .rsi (by decide)).trans setup.left
  · rw [zero, BitVec.add_zero]
    exact (called_reg s.rip false (lowerSetup s) .rdx (by decide)).trans setup.right
  · rw [zero, BitVec.add_zero]
    exact (called_reg s.rip false (lowerSetup s) .rdi (by decide)).trans setup.dst

private theorem higher_grants {s : Cpu} {a : Authority} (b : Boundary s)
    (allowed : Grants s a) (mapped : Placed s (highCall s) a) :
    Crypto.BlsFpSub.X86_64.Grants (calleeAddr s.rip) a 0 (highCall s) := by
  have setup := upper_setup s b
  exact leaf_grants b allowed mapped true
    ((called_reg s.rip true (upperSetup s) .rsi (by decide)).trans setup.left)
    ((called_reg s.rip true (upperSetup s) .rdx (by decide)).trans setup.right)
    ((called_reg s.rip true (upperSetup s) .rdi (by decide)).trans setup.dst) (high_stack s b)

attribute [local irreducible] lowerSetup lowCall lowReturn upperSetup highCall highReturn fullRun

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem run {s : Cpu} {a : Authority} (b : Boundary s) (mapped : Placed s s a) (allowed : Grants s a) :
    ∃ t, Routes s a t ∧ Path s a s t.events (fullRun s) := by
  have firstSite := lower_setup s b.live
  have low := lower_effect s b
  have secondSite := upper_setup s b
  have upper := upper_effect s b
  have finish := serial s b
  have atStart : s.rip = s.rip + BitVec.ofNat 64 0 := by simp
  obtain ⟨ee, er, ep⟩ := wrapper_fragment mapped fragment_checks.1 atStart
    (enter_grants s b a allowed) (by decide +kernel) (fixed_enter s) firstSite.live
  let endEntry := ep.keeps_placed mapped
  have lowerBranch := dispatch_path b endEntry allowed false firstSite.pc firstSite.live firstSite.stack (fixed_low_call s)
  let startFirst := lowerBranch.keeps_placed endEntry
  obtain ⟨ea, ar, ap⟩ := leaf_fragment startFirst (fixed_low_pc s) (low_live s b)
    (lower_grants b allowed startFirst) (fixed_low s)
  let endFirst := ap.keeps_placed startFirst
  obtain ⟨em, mr, mp⟩ := wrapper_fragment endFirst fragment_checks.2.1 low.next
    (upper_grants a (lowReturn s)) (by decide +kernel) (fixed_middle s) secondSite.live
  let endMiddle := mp.keeps_placed endFirst
  have higherBranch := dispatch_path b endMiddle allowed true secondSite.pc secondSite.live secondSite.stack (fixed_high_call s)
  let startLast := higherBranch.keeps_placed endMiddle
  obtain ⟨eb, br, bp⟩ := leaf_fragment startLast (fixed_high_pc s) (high_live s b)
    (higher_grants b allowed startLast) (fixed_high s)
  let endLast := bp.keeps_placed startLast
  obtain ⟨ex, xr, xp⟩ := wrapper_fragment endLast fragment_checks.2.2 upper.next
    (leave_grants s b a allowed) (by decide +kernel) (fixed_exit s) finish.live
  exact ⟨⟨ee, callEvent false (lowerSetup s), ea, em, callEvent true (upperSetup s), eb, ex⟩,
    ⟨er, rfl, ar, mr, rfl, br, xr⟩,
    (((((ep.append lowerBranch).append ap).append mp).append higherBranch).append bp).append xp⟩

theorem Routes.count {s : Cpu} {a : Authority} {t : Trace} (r : Routes s a t) : t.events.length = 122 := by
  simp only [Trace.events, List.length_append, List.length_singleton,
    r.enter.event_count, r.first.event_count, r.prepare.event_count, r.last.event_count, r.leave.event_count]
  decide +kernel

end Crypto.BlsFp2Sub.X86_64
