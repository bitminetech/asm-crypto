import Proofs.BlsFp12Square.X86Stages
import Proofs.BlsFp12Square.X86Tail

namespace Crypto.BlsFp12Square.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg Event platformState)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside coefficient_valid element values fp6_bytes_agree)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants fragment_replay data_grants_append)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp6Neg (fullRegion fp2_bytes_agree readFp6)
open Crypto.BlsFp12Conjugate (copied_outside slices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta)

structure NativeResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : values (byteView out.mem) (layout c.cpu).result =
    reference (element (byteView c.cpu.mem) (layout c.cpu).input)
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  sp : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(whole (layout c.cpu).result).Contains p →
    out.mem.read p = c.cpu.mem.read p

structure Transcript (start out : Cpu) (a : Authority) (events : List Event) : Prop where
  route : ∃ head middle tail body,
    Crypto.P256.ModAdd.X86_64.Replay x86Instructions start.rip a start capture head (captureState start) ∧
    StagesTrace start a (captureState start) stages middle ∧
    Crypto.P256.ModAdd.X86_64.Replay x86Instructions start.rip a body (returnCode 872#64 7) tail out ∧
    body.rip = start.rip + 227#64 ∧ Pointers start body ∧ body.ms = none ∧ Completed start body out ∧
    events = head ++ (middle ++ tail)

private theorem capture_outside {base : Val} (c : Invocation base) (p : Val) (away : ¬(parentSpill c.cpu).Contains p) :
    (byteView (captureState c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have cap := capture_effect c.cpu c.live
  rw [cap.mem]
  have delta := caller_outside_delta _ (parent_valid c) p away
  rw [frame_base] at delta
  rw [← frame_saved_memory .entry]
  exact congrArg (fun v => some (none, v)) (frame_saved_outside .entry c.cpu p delta)

private theorem stable_input {base : Val} (c : Invocation base) (i : Fin 2) :
    readFp6 (byteView (captureState c.cpu).mem) (coefficientAt (layout c.cpu).input i) =
      readFp6 (byteView c.cpu.mem) (coefficientAt (layout c.cpu).input i) := by
  apply fp6_bytes_agree _ _ (coefficient_valid c.inputValid i)
  exact fun p h => capture_outside c p (fun spill => c.stackInput p
    ⟨inside_parent c spill, coefficient_inside c.inputValid i p h⟩)

theorem parent_child_apart {base : Val} (c : Invocation base) :
    (parentSpill c.cpu).Disjoint (layout c.cpu).child := by
  rw [child_slice]
  exact fun p h => slices_disjoint (stack c.cpu) 0 1152 2024 48 c.stackValid (by decide)
    (by change 2024+48 ≤ 2072; decide) (by decide) (by decide) p h.symm

theorem parent_work_apart {base : Val} (c : Invocation base) :
    (parentSpill c.cpu).Disjoint (workArea (layout c.cpu)) := by
  rw [work_slice]
  exact fun p h => slices_disjoint (stack c.cpu) 1152 864 2024 48 c.stackValid (by decide)
    (by change 2024+48 ≤ 2072; decide) (by decide) (by decide) p h.symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem serial {base : Val} (c : Invocation base) :
    ∃ out events, Path c.cpu c.authority c.cpu events out ∧ NativeResult c out ∧
      Transcript c.cpu out c.authority events := by
  have captured := capture_effect c.cpu c.live
  obtain ⟨head, entry⟩ := fragment_replay fragments.1
    (show c.cpu.rip = c.cpu.rip + BitVec.ofNat 64 0 by simp)
    (c.placed.image .wrapper) (c.placed.exec .wrapper) (prepare_grants c) captured.live
  have entryPath : Path c.cpu c.authority c.cpu head (captureState c.cpu) := by
    simpa only [List.append_nil] using Path.localSegment (wrapper_replay entry (by decide +kernel)) (.nil _)
  have placed := c.placed.of_cells c.codeValid (fun i p code => capture_outside c p (fun h =>
    c.stackCode i p ⟨inside_parent c h, code⟩))
  have initialCtx : Context c.cpu c.cpu := ⟨c.modulus, c.inverse⟩
  have ctx := Context.of_cells c initialCtx (fun p pool => capture_outside c p (fun h =>
    c.stackPool p ⟨inside_parent c h, pool⟩))
  have input := stable_input c
  have can : CanonicalMemory (layout c.cpu) (byteView (captureState c.cpu).mem) [] true :=
    ⟨fun _ i => (input i).symm ▸ c.inputCanonical i, fun _ no => by cases no⟩
  obtain ⟨s, middle, body⟩ := run_stages c stages 23 _ [] true placed ctx captured.pointers captured.live
    captured.pc can checked_bounds certified_stages fragments.2.1
  have saved (p : Val) (held : (parentSpill c.cpu).Contains p) :
      (byteView s.mem).cells p = (byteView (pushedMemory c.cpu 6)).cells p :=
    (body.outside p (fun h => parent_child_apart c p ⟨held, h⟩)
      (fun h => parent_work_apart c p ⟨held, h⟩)
      (fun h => c.stackOutput p ⟨inside_parent c held, h⟩)).trans (congrArg (fun m => (byteView m).cells p) captured.mem)
  have linkHeld (p : Val) (held : (link c.cpu).Contains p) :
      (byteView s.mem).cells p = (byteView c.cpu.mem).cells p :=
    (body.outside p (fun h => c.stackLink p ⟨child_inside c p h, held⟩)
      (fun h => c.stackLink p ⟨work_inside c p h, held⟩)
      (fun h => c.outputLink p ⟨h, held⟩)).trans
      (capture_outside c p (fun h => c.stackLink p ⟨inside_parent c h, held⟩))
  have finish := finish c body.pointers body.live saved linkHeld
  have data := leave_grants c body.live body.pointers.work
  have finalPlaced : Placed c.cpu s c.authority := placed.of_cells c.codeValid (by
    intro i p codeHit
    apply body.outside p
    · exact fun h => c.stackCode i p ⟨child_inside c p h, codeHit⟩
    · exact fun h => c.stackCode i p ⟨work_inside c p h, codeHit⟩
    · exact fun h => c.outputCode i p ⟨h, codeHit⟩)
  obtain ⟨tail, ret⟩ := fragment_replay fragments.2.2 body.cursor (finalPlaced.image .wrapper)
    (finalPlaced.exec .wrapper) data (show (completed s).ms = none from finish.live)
  have exitPath : Path c.cpu c.authority s tail (completed s) := by
    simpa only [List.append_nil] using Path.localSegment (wrapper_replay ret (by decide +kernel)) (.nil _)
  have entire := entryPath.append (body.path.append exitPath)
  have semantic : Flow (layout c.cpu) plan (byteView (captureState c.cpu).mem) (byteView s.mem) := by
    have stagesMap : stages.map Prod.fst = plan := rfl
    simpa only [stagesMap] using body.flow
  have value := semantic.value (valid_layout c)
  have original : element (byteView (captureState c.cpu).mem) (layout c.cpu).input =
      element (byteView c.cpu.mem) (layout c.cpu).input := by
    unfold element
    have lo := input 0
    change readFp6 (byteView (captureState c.cpu).mem) ((layout c.cpu).input + 0#64) =
      readFp6 (byteView c.cpu.mem) ((layout c.cpu).input + 0#64) at lo
    rw [BitVec.add_zero] at lo
    have hi : readFp6 (byteView (captureState c.cpu).mem) ((layout c.cpu).input + 288#64) =
        readFp6 (byteView c.cpu.mem) ((layout c.cpu).input + 288#64) := input 1
    rw [lo, hi]
  rw [original] at value
  refine ⟨_, _, entire, ⟨?_, finish.ret, finish.stack, finish.live, finish.saved, entire.platform, ?_⟩, ?_⟩
  · rw [finish.committed]
    exact value
  · intro p w e
    apply byte_from_cells
    rw [finish.committed]
    exact (body.outside p (fun h => w (child_inside c p h)) (fun h => w (work_inside c p h)) e).trans
      (capture_outside c p (fun h => w (inside_parent c h)))
  · exact ⟨head, middle, tail, s, entry, body.trace, ret, body.cursor, body.pointers, body.live, finish, rfl⟩

end Crypto.BlsFp12Square.X86_64
