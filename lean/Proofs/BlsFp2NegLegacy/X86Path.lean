import Proofs.BlsFp2NegLegacy.X86Grants

namespace Crypto.BlsFp2NegLegacy.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (Replay fragment_replay)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFpNeg.X86_64.Standard.ActualRules (entry_path EntryGrants)

open Crypto.BlsFp2MulNr.X86_64 (temporary input output)
open Crypto.BlsFp2Neg.X86_64 (argOffset)
open Crypto.BlsFpNeg.X86_64.Standard (fullCode)
open Crypto.BlsFp12Conjugate (slice_inside slice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
variable {adx : Bool}

private theorem Path.solo {start curr out : Cpu} {a : Authority} {ops : List Instr}
    {events : List Event} (image : Image) (segment : Crypto.X86_64.FieldReplay.Replay image.decoder (Image.bytes adx image) (Image.address adx start image) a curr ops events out) :
    Path adx start a curr events out := by
  rw [← List.append_nil events]
  exact .segment image segment (.nil _)

def wrapperShape (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

private theorem wrapper_replay {s t : Cpu} {ops : List Instr} {events : List Event}
    {base : Val} {a : Authority} (h : Replay (wrapper adx) base a s ops events t)
    (checked : ops.all wrapperShape = true) :
    Crypto.X86_64.FieldReplay.Replay Image.wrapper.decoder (wrapper adx) base a s ops events t := by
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
    (mapped : Placed adx start curr a)
    (checked : Crypto.P256.ModAdd.X86_64.checkFragment (wrapper adx) off ops = true)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 off)
    (allowed : Crypto.P256.ModAdd.X86_64.DataGrants a ops curr)
    (scalar : ops.all wrapperShape = true)
    (value : execute ops curr = next) (live : next.ms = none) :
    ∃ events, Replay (wrapper adx) start.rip a curr ops events next ∧ Path adx start a curr events next := by
  obtain ⟨events, segment⟩ := fragment_replay (s := curr) checked pc (mapped.image .wrapper)
    (mapped.code .wrapper) allowed (value.symm ▸ live)
  rw [value] at segment
  exact ⟨events, segment, Path.solo .wrapper (wrapper_replay segment scalar)⟩

private theorem leaf_fragment {start curr next : Cpu} {a : Authority} (mapped : Placed adx start curr a)
    (pc : curr.rip = callee adx start.rip) (live : curr.ms = none)
    (grants : EntryGrants (callee adx start.rip) a curr)
    (value : execute fullCode curr = next) :
    ∃ events, Crypto.BlsFpNeg.X86_64.Standard.ActualRules.Replay Crypto.BlsFpNeg.StandardImage.x86Instructions (callee adx start.rip) a curr fullCode events next ∧
      Path adx start a curr events next := by
  obtain ⟨events, segment⟩ := entry_path (s := curr) pc (mapped.image .coefficient) live grants (mapped.code .coefficient).separate
  rw [value] at segment
  exact ⟨events, segment, Path.solo .coefficient segment⟩

private theorem call_grants {s u : Cpu} {a : Authority} (high : Bool) (b : Boundary adx s)
    (allowed : Grants adx s a) (mapped : Placed adx s u a)
    (pc : u.rip = s.rip + BitVec.ofNat 64 (callOffset high)) (sp : u.regs.get .rsp = temporary s) :
    PermittedAccesses a u (callInstruction adx high) (callEvent adx high u).2.2 := by
  constructor
  · rintro p ⟨i, fit, rfl⟩
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply (mapped.code .wrapper).code
    rw [show byteLength (Image.bytes adx .wrapper) = 244 by cases adx <;> decide +kernel]
    have short : i < 5 := fit
    cases high
    · change 119 + i < 244; omega
    · change 224 + i < 244; omega
  · intro access listed p inside
    change access ∈ [⟨true, u.regs.get .rsp - 8#64, 8⟩] at listed
    obtain rfl := List.mem_singleton.mp listed
    obtain ⟨i, fit, rfl⟩ := inside
    rw [sp, show temporary s - 8#64 = (stack s).base by simp [temporary, stack, BitVec.sub_sub]]
    exact allowed.stackWrite _ (caller_region_contains_offset _ b.stackValid i
      (by change i < 8 at fit; change i < 112; omega))

structure Events where
  setup : List Event
  jump : Event
  leaf : List Event

def Events.all (e : Events) := e.setup ++ [e.jump] ++ e.leaf

structure Segment (adx : Bool) (s : Cpu) (a : Authority) (high : Bool) (u : Cpu) (e : Events) : Prop where
  setup : Replay (wrapper adx) s.rip a u (prepare high) e.setup (prepared high u)
  jump : e.jump = callEvent adx high (prepared high u)
  leaf : Crypto.BlsFpNeg.X86_64.Standard.ActualRules.Replay Crypto.BlsFpNeg.StandardImage.x86Instructions
    (callee adx s.rip) a (invoke adx high u) fullCode e.leaf (returned adx high u)

theorem invoke_state {s u : Cpu} {high : Bool} (b : Boundary adx s) (r : Ready adx s high u) :
    (invoke adx high u).rip = callee adx s.rip ∧ (invoke adx high u).ms = none ∧
    (invoke adx high u).regs.get .rdi = temporary s ∧
    (invoke adx high u).regs.get .rsi = lane (output s) high ∧
    (invoke adx high u).regs.get .rsp = (stack s).base ∧
    (prepared high u).rip = s.rip + BitVec.ofNat 64 (callOffset high) ∧
    (prepared high u).regs.get .rsp = temporary s ∧ (prepared high u).ms = none := by
  obtain ⟨other, h⟩ := r.args
  have prep : Prepared high u (prepared high u) := prepare_effect high u h.live h.scratch h.input h.separate
  have pc : (prepared high u).rip = s.rip + BitVec.ofNat 64 (callOffset high) := by
    rw [prep.pc, h.pc, BitVec.add_assoc]
    cases high <;> rfl
  have transfer : invoke adx high u = called adx s.rip high (prepared high u) :=
    call_effect adx _ high _ prep.live pc b.target
  rw [transfer]
  refine ⟨rfl, prep.live, ?_, ?_, ?_, pc, prep.stack.trans r.sp, prep.live⟩
  · simp (config := {decide := true}) [called, Regs.get_set_ne, prep.input, r.sp]
  · simp (config := {decide := true}) [called, Regs.get_set_ne, prep.output, r.dst]
    cases high <;> simp [lane, argOffset]
  · simp [called, Regs.get_set_same, prep.stack, r.sp, temporary, stack, BitVec.sub_sub]

attribute [local irreducible] entered returned invoke prepared finished complete

theorem phase_path {s u : Cpu} {a : Authority} {high : Bool} (b : Boundary adx s)
    (r : Ready adx s high u) (mapped : Placed adx s u a) (g : Grants adx s a) :
    ∃ e, Segment adx s a high u e ∧ Path adx s a u e.all (returned adx high u) := by
  obtain ⟨pc, live, src, dst, stackAt, sitePC, sp, running⟩ := invoke_state b r
  obtain ⟨other, h⟩ := r.args
  have check : Crypto.P256.ModAdd.X86_64.checkFragment (wrapper adx)
      (if high then 124 else 20) (prepare high) = true := by
    cases high
    · exact (fragment_checks adx).2.1
    · exact (fragment_checks adx).2.2.1
  obtain ⟨ev, seg, setup⟩ := wrapper_fragment mapped check
    (by cases high <;> exact h.pc) (phase_grants b g r)
    (by cases high <;> decide +kernel) (by rw [prepared]) running
  have atJump := setup.keeps_placed mapped
  have jump : Path adx s a (prepared high u) [callEvent adx high (prepared high u)] (invoke adx high u) := by
    have transfer : invoke adx high u = called adx s.rip high (prepared high u) := by
      rw [invoke]; exact call_effect adx _ high _ running sitePC b.target
    rw [transfer]
    exact .call high running
      (fetch_loaded (atJump.image .wrapper) sitePC (call_cert adx high).2 (call_cert adx high).1)
      sitePC b.target (call_grants high b g atJump sitePC sp) (.nil _)
  have next := jump.keeps_placed atJump
  have access : EntryGrants (callee adx s.rip) a (invoke adx high u) := by
    refine ⟨(next.code .coefficient).code, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [src]
      apply g.stackRead
      apply slice_inside _ 8 48 b.stackValid (by change 8+48 ≤ 112; decide) (by decide)
      rw [scratch_eq]
      exact caller_region_contains_offset _ b.scratch j hj
    · intro j hj
      exact g.constants _ (caller_region_contains_offset _ b.constants j hj)
    · intro j hj
      rw [dst]
      apply g.result
      by_contra outside
      exact outside_lane b.output outside high (caller_region_contains_offset _ (lane_valid b.output high) j hj)
    · intro j hj
      rw [stackAt]
      exact g.stackRead _ (caller_region_contains_offset _ b.stackValid j (by change j < 112; omega))
  obtain ⟨body, leaf, path⟩ := leaf_fragment next pc live access
    (show execute fullCode (invoke adx high u) = returned adx high u by rw [returned])
  exact ⟨⟨ev, _, body⟩, ⟨seg, rfl, leaf⟩, (setup.append jump).append path⟩

structure Trace where
  prologue : List Event
  low : Events
  high : Events
  epilogue : List Event

def Trace.events (t : Trace) := t.prologue ++ t.low.all ++ t.high.all ++ t.epilogue

structure Route (adx : Bool) (s : Cpu) (a : Authority) (t : Trace) : Prop where
  first : Replay (wrapper adx) s.rip a s enter t.prologue (entered s)
  low : Segment adx s a false (entered s) t.low
  high : Segment adx s a true (returned adx false (entered s)) t.high
  last : Replay (wrapper adx) s.rip a (finished adx s) (returnCode 56#64 4) t.epilogue (complete adx s)

theorem run (s : Cpu) (b : Boundary adx s) {a : Authority} (g : Grants adx s a)
    (mapped : Placed adx s s a) :
    ∃ t, Route adx s a t ∧ Path adx s a s t.events (complete adx s) := by
  obtain ⟨lower, upper, cursor⟩ := stages adx s b
  obtain ⟨ev, seg, prologue⟩ := wrapper_fragment mapped (fragment_checks adx).1
    (by simp) (prepare_grants s b a g) (by decide +kernel)
    (by rw [entered]) (entry s b.live).live
  obtain ⟨e, lo, first⟩ := phase_path b lower (prologue.keeps_placed mapped) g
  obtain ⟨f, hi, last⟩ := phase_path b upper (first.keeps_placed (prologue.keeps_placed mapped)) g
  have route : Path adx s a s (ev ++ e.all ++ f.all) (finished adx s) := by
    rw [finished]; exact (prologue.append first).append last
  obtain ⟨ep, final, epilogue⟩ := wrapper_fragment (route.keeps_placed mapped)
    (fragment_checks adx).2.2.2 cursor (leave_grants s b a g (body adx s b))
    (by decide +kernel) (by rw [complete]) (serial_result adx s b).1.live
  exact ⟨⟨ev, e, f, ep⟩, ⟨seg, lo, hi, final⟩, route.append epilogue⟩

end Crypto.BlsFp2NegLegacy.X86_64
