import Proofs.BlsFp6MulV.X86Grants

namespace Crypto.BlsFp6MulV.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (Replay fragment_replay checkFragment DataGrants)
open Crypto.HMACSHA256.X86_64 (returnCode)

def wrapperShape (i : Instr) : Bool :=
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

theorem wrapper_fragment {start curr next : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (mapped : Placed start curr a) (checked : checkFragment x86Instructions off ops = true)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 off) (allowed : DataGrants a ops curr)
    (scalar : ops.all wrapperShape = true) (value : execute ops curr = next) (live : next.ms = none) :
    ∃ events, Replay x86Instructions start.rip a curr ops events next ∧ Path start a curr events next := by
  obtain ⟨events, segment⟩ := fragment_replay (s := curr) checked pc (mapped.image .wrapper)
    (mapped.code .wrapper) allowed (value.symm ▸ live)
  rw [value] at segment
  refine ⟨events, segment, ?_⟩
  rw [← List.append_nil events]
  exact .segment .wrapper (wrapper_replay segment scalar) (.nil _)

open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Neg (fullRegion fp2Region coefficients_disjoint)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

def Phase.offset : Phase → Nat
  | .high => 36
  | .middle => 215
  | .low => 391

theorem phase_cert (kind : Phase) :
    checkFragment x86Instructions kind.offset (kind.setup ++ copy) = true ∧
      (kind.setup ++ copy).all wrapperShape = true := by
  cases kind <;> decide +kernel

theorem fragments :
    (checkFragment x86Instructions 0 prepare = true ∧ prepare.all wrapperShape = true) ∧
    (checkFragment x86Instructions 566 (returnCode 104#64 4) = true ∧
      (returnCode 104#64 4).all wrapperShape = true) := by decide +kernel

private theorem jump_grants (s : Cpu) (b : Boundary s) (p : Prepared s (arguments s))
    {a : Authority} (g : Grants s a) (mapped : Placed s (arguments s) a) :
    PermittedAccesses a (arguments s) CallSite.wrapper.op (callEvent .wrapper (arguments s)).2.2 := by
  constructor
  · rintro addr ⟨i, fit, rfl⟩
    rw [p.pc, BitVec.add_assoc, ← show BitVec.ofNat 64 31 = 31#64 from rfl, ← BitVec.ofNat_add]
    apply (mapped.code .wrapper).code
    rw [show byteLength Image.wrapper.bytes = 581 by decide +kernel]
    change i < 5 at fit
    omega
  · intro access listed addr inside
    change access ∈ [⟨true, (arguments s).regs.get .rsp - 8#64, 8⟩] at listed
    obtain rfl := List.mem_singleton.mp listed
    obtain ⟨i, fit, rfl⟩ := inside
    rw [p.rsp, ← link_base]
    have held := caller_region_contains_offset (innerLink s)
      (slice_valid _ 112 8 b.stackValid (by change 112+8 ≤ 272; decide) (by decide)) _ fit
    exact g.stackWrite _ (slice_inside _ 112 8 b.stackValid (by change 112+8 ≤ 272; decide) (by decide) _ held)

private theorem jump (s : Cpu) (b : Boundary s) (p : Prepared s (arguments s)) {a : Authority}
    (g : Grants s a) (mapped : Placed s (arguments s) a) :
    Path s a (arguments s) [callEvent .wrapper (arguments s)] (child s) :=
  .call .wrapper p.live (fetch_loaded (mapped.image .wrapper) p.pc (call_cert .wrapper).2 (call_cert .wrapper).1)
    p.pc b.childTarget (jump_grants s b p g mapped) (.nil _)

private theorem fit_piece {base : Val} (valid : (fullRegion base).Valid) (off : Nat) (fit : off+96 ≤ 288) :
    (copiedRegion (base + BitVec.ofNat 64 off) 12).Valid :=
  slice_valid (fullRegion base) off 96 valid fit (by decide)

private theorem read_piece {a : Authority} {base : Val} (valid : (fullRegion base).Valid) (off : Nat)
    (fit : off+96 ≤ 288) (granted : Crypto.BlsFp2MulNr.X86_64.Readable a (fullRegion base)) :
    Crypto.BlsFp2MulNr.X86_64.Readable a (copiedRegion (base + BitVec.ofNat 64 off) 12) :=
  fun addr h => granted addr (slice_inside (fullRegion base) off 96 valid fit (by decide) _ h)

private theorem write_piece {a : Authority} {base : Val} (valid : (fullRegion base).Valid) (off : Nat)
    (fit : off+96 ≤ 288) (granted : Crypto.BlsFp2MulNr.X86_64.Writable a (fullRegion base)) :
    Crypto.BlsFp2MulNr.X86_64.Writable a (copiedRegion (base + BitVec.ofNat 64 off) 12) :=
  fun addr h => granted addr (slice_inside (fullRegion base) off 96 valid fit (by decide) _ h)

private theorem phase_fragment (kind : Phase) {s curr : Cpu} {a : Authority}
    (placed : Placed s curr a) (pc : curr.rip = s.rip + BitVec.ofNat 64 kind.offset) (live : curr.ms = none)
    (d : (copiedRegion (kind.target curr) 12).Valid) (r : (copiedRegion (kind.source curr) 12).Valid)
    (apart : (copiedRegion (kind.target curr) 12).Disjoint (copiedRegion (kind.source curr) 12))
    (read : Crypto.BlsFp2MulNr.X86_64.Readable a (copiedRegion (kind.source curr) 12))
    (write : Crypto.BlsFp2MulNr.X86_64.Writable a (copiedRegion (kind.target curr) 12))
    {out : Cpu} (run : kind.run curr = out) (final : out.ms = none) :
    ∃ events, Replay x86Instructions s.rip a curr (kind.setup ++ copy) events out ∧ Path s a curr events out :=
  wrapper_fragment placed (phase_cert kind).1 pc (phase_grants kind curr a live d r apart read write)
    (phase_cert kind).2 run final

structure Trace where
  entry : List Event
  child : Crypto.BlsFp2MulNr.X86_64.Trace
  high : List Event
  middle : List Event
  low : List Event
  finish : List Event

def Trace.events (trace : Trace) (s : Cpu) :=
  trace.entry ++ [callEvent .wrapper (arguments s)] ++ trace.child.events ++ trace.high ++
    trace.middle ++ trace.low ++ trace.finish

structure Route (s : Cpu) (a : Authority) (t : Trace) : Prop where
  entry : Replay x86Instructions s.rip a s prepare t.entry (arguments s)
  child : ChildExecution s a t.child
  high : Replay x86Instructions s.rip a (afterChild s) (Phase.high.setup ++ copy) t.high (afterHigh s)
  middle : Replay x86Instructions s.rip a (afterHigh s) (Phase.middle.setup ++ copy) t.middle (afterMiddle s)
  low : Replay x86Instructions s.rip a (afterMiddle s) (Phase.low.setup ++ copy) t.low (afterCopy s)
  finish : Replay x86Instructions s.rip a (afterCopy s) (returnCode 104#64 4) t.finish (complete s)
  rotation : Rotation s
  abi : ABI s
  path : Path s a s (t.events s) (complete s)

attribute [local irreducible] arguments afterChild afterHigh afterMiddle afterCopy complete

theorem run (s : Cpu) (b : Boundary s) {a : Authority} (g : Grants s a) (placed : Placed s s a) : ∃ t, Route s a t := by
  have p := prepared s b.live
  have start : s.rip = s.rip + BitVec.ofNat 64 0 := by simp
  obtain ⟨pre, prefixRun, prefixPath⟩ := wrapper_fragment placed fragments.1.1 start
    (prepare_grants s b a g) fragments.1.2 (by rw [arguments]) p.live
  have before := prefixPath.keeps_placed placed
  have callRun := jump s b p g before
  have atChild := callRun.keeps_placed before
  obtain ⟨inner, c⟩ := child_effect s b p atChild g
  have rotated := rotation_effect s b c
  have fin := serial_abi s b c p rotated
  have sh : Phase.high.source (afterChild s) = input s + 96#64 := congrArg (· + 96#64) c.src
  have dh : Phase.high.target (afterChild s) = output s + 192#64 := congrArg (· + 192#64) c.dst
  obtain ⟨hi, high, highPath⟩ := phase_fragment .high (c.path.keeps_placed atChild) c.returns c.live
    (by rw [dh]; exact fit_piece b.outputValid 192 (by decide))
    (by rw [sh]; exact fit_piece b.inputValid 96 (by decide))
    (by rw [dh, sh]; exact coefficients_disjoint b.outputValid b.inputValid b.shares 2 1 (by decide))
    (by rw [sh]; exact read_piece b.inputValid 96 (by decide) g.input)
    (by rw [dh]; exact write_piece b.outputValid 192 (by decide) g.result) (by rw [afterHigh]) rotated.high.live
  have midPC : (afterHigh s).rip = s.rip + BitVec.ofNat 64 Phase.middle.offset := by
    rw [rotated.high.pc, c.returns, resume, BitVec.add_assoc]; rfl
  have sm : Phase.middle.source (afterHigh s) = input s := by
    change (afterHigh s).regs.get .rbp + 0#64 = input s
    rw [BitVec.add_zero, rotated.high.savedSrc, c.src]
  have dm : Phase.middle.target (afterHigh s) = output s + 96#64 := congrArg (· + 96#64) (rotated.high.savedDst.trans c.dst)
  obtain ⟨mid, middle, middlePath⟩ := phase_fragment .middle (highPath.keeps_placed (c.path.keeps_placed atChild)) midPC
    rotated.high.live
    (by rw [dm]; exact fit_piece b.outputValid 96 (by decide))
    (by rw [sm]; simpa only [BitVec.add_zero] using fit_piece b.inputValid 0 (by decide))
    (by
      rw [dm, sm]
      simpa [Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset] using
        coefficients_disjoint b.outputValid b.inputValid b.shares 1 0 (by decide))
    (by rw [sm]; simpa only [BitVec.add_zero] using read_piece b.inputValid 0 (by decide) g.input)
    (by rw [dm]; exact write_piece b.outputValid 96 (by decide) g.result)
    (by rw [afterMiddle]) rotated.middle.live
  have lowPC : (afterMiddle s).rip = s.rip + BitVec.ofNat 64 Phase.low.offset := by
    rw [rotated.middle.pc, midPC, BitVec.add_assoc]; rfl
  have sl : Phase.low.source (afterMiddle s) = temporary s := by
    change (afterMiddle s).regs.get .rsp + 0#64 = temporary s
    rw [BitVec.add_zero, rotated.middle.stack, rotated.high.stack, c.stack]
  have dl : Phase.low.target (afterMiddle s) = output s := by
    change (afterMiddle s).regs.get .rbx + 0#64 = output s
    rw [BitVec.add_zero, rotated.middle.savedDst, rotated.high.savedDst, c.dst]
  have wholeSource := middlePath.keeps_placed (highPath.keeps_placed (c.path.keeps_placed atChild))
  obtain ⟨lo, low, lowPath⟩ := phase_fragment .low wholeSource lowPC rotated.middle.live
    (by rw [dl]; simpa only [BitVec.add_zero] using fit_piece b.outputValid 0 (by decide))
    (by
      rw [sl]
      change (fp2Region (temporary s)).Valid
      rw [← scratch_region]
      exact slice_valid _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide))
    (by
      rw [dl, sl]
      intro addr both
      have hit : (scratch s).Contains addr := (scratch_region s).symm ▸ both.2
      have out : (slice (fullRegion (output s)) 0 96).Contains addr := by simpa [slice, copiedRegion, fullRegion] using both.1
      exact b.stackOutput addr ⟨slice_inside _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide) _ hit,
        slice_inside _ 0 96 b.outputValid (by change 0+96 ≤ 288; decide) (by decide) _ out⟩)
    (by
      rw [sl]
      intro addr h
      have hit : (scratch s).Contains addr := (scratch_region s).symm ▸ h
      exact g.stackRead _ (slice_inside _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide) _ hit))
    (by rw [dl]; simpa only [BitVec.add_zero] using write_piece b.outputValid 0 (by decide) g.result)
    (by rw [afterCopy]) rotated.live
  obtain ⟨ending, endRun, endPath⟩ := wrapper_fragment (lowPath.keeps_placed wholeSource) fragments.2.1 rotated.cursor
    (leave_grants s b a g rotated) fragments.2.2 (by rw [complete]) fin.live
  refine ⟨⟨pre, inner, hi, mid, lo, ending⟩, prefixRun, c, high, middle, low, endRun, rotated, fin, ?_⟩
  simpa only [Trace.events, List.append_assoc] using
    prefixPath.append (callRun.append (c.path.append (highPath.append (middlePath.append (lowPath.append endPath)))))

end Crypto.BlsFp6MulV.X86_64
