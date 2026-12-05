import Proofs.BlsFp12Mul.X86Stages
import Proofs.BlsFp12Mul.X86Tail

namespace Crypto.BlsFp12Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg Event platformState)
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
    reference (element (byteView c.cpu.mem) (layout c.cpu).left) (element (byteView c.cpu.mem) (layout c.cpu).right)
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
    Crypto.P256.ModAdd.X86_64.Replay x86Instructions start.rip a body (copyArgs ++ copy ++ returnCode 1160#64 7) tail out ∧
    body.rip = start.rip + 244#64 ∧ Pointers start body ∧ body.ms = none ∧ Completed start body out ∧
    events = head ++ (middle ++ tail)

private theorem capture_outside {base : Val} (c : Invocation base) (p : Val) (away : ¬(parentSpill c.cpu).Contains p) :
    (byteView (captureState c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have cap := capture_effect c.cpu c.live
  rw [cap.mem]
  have delta := caller_outside_delta _ (parent_valid c) p away
  rw [frame_base] at delta
  rw [← frame_saved_memory .entry]
  exact congrArg (fun v => some (none, v)) (frame_saved_outside .entry c.cpu p delta)

private theorem inputs {base : Val} (c : Invocation base) :
    (∀ i, readFp6 (byteView (captureState c.cpu).mem) (coefficientAt (layout c.cpu).left i) =
      readFp6 (byteView c.cpu.mem) (coefficientAt (layout c.cpu).left i)) ∧
    (∀ i, readFp6 (byteView (captureState c.cpu).mem) (coefficientAt (layout c.cpu).right i) =
      readFp6 (byteView c.cpu.mem) (coefficientAt (layout c.cpu).right i)) := by
  constructor
  · intro i
    apply fp6_bytes_agree _ _ (coefficient_valid c.leftValid i)
    exact fun p h => capture_outside c p (fun spill => c.stackLeft p
      ⟨inside_parent c spill, coefficient_inside c.leftValid i p h⟩)
  · intro i
    apply fp6_bytes_agree _ _ (coefficient_valid c.rightValid i)
    exact fun p h => capture_outside c p (fun spill => c.stackRight p
      ⟨inside_parent c spill, coefficient_inside c.rightValid i p h⟩)

theorem parent_child_apart {base : Val} (c : Invocation base) :
    (parentSpill c.cpu).Disjoint (layout c.cpu).child := by
  rw [child_slice]
  exact fun p h => slices_disjoint (stack c.cpu) 0 1152 2312 48 c.stackValid (by decide)
    (by change 2312+48 ≤ 2360; decide) (by decide) (by decide) p h.symm

theorem parent_work_apart {base : Val} (c : Invocation base) :
    (parentSpill c.cpu).Disjoint (workArea (layout c.cpu)) := by
  rw [work_slice]
  exact fun p h => slices_disjoint (stack c.cpu) 1152 1152 2312 48 c.stackValid (by decide)
    (by change 2312+48 ≤ 2360; decide) (by decide) (by decide) p h.symm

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
  obtain ⟨left, right⟩ := inputs c
  have can : CanonicalMemory (layout c.cpu) (byteView (captureState c.cpu).mem) [] :=
    ⟨fun i => (left i).symm ▸ c.leftCanonical i, fun i => (right i).symm ▸ c.rightCanonical i,
      fun _ no => by cases no⟩
  obtain ⟨s, middle, body⟩ := run_stages c stages 26 _ [] placed ctx captured.pointers captured.live
    captured.pc can checked_bounds certified_stages fragments.2.1
  have outLow (p : Val) (h : (fullRegion (layout c.cpu).result).Contains p) :
      (whole (layout c.cpu).result).Contains p :=
    coefficient_inside c.outputValid 0 p (by simpa [coefficientAt] using h)
  have saved (p : Val) (held : (parentSpill c.cpu).Contains p) :
      (byteView s.mem).cells p = (byteView (pushedMemory c.cpu 6)).cells p :=
    (body.outside p (fun h => parent_child_apart c p ⟨held, h⟩)
      (fun h => parent_work_apart c p ⟨held, h⟩)
      (fun h => c.stackOutput p ⟨inside_parent c held, outLow p h⟩)).trans (congrArg (fun m => (byteView m).cells p) captured.mem)
  have linkHeld (p : Val) (held : (link c.cpu).Contains p) :
      (byteView s.mem).cells p = (byteView c.cpu.mem).cells p :=
    (body.outside p (fun h => c.stackLink p ⟨child_inside c p h, held⟩)
      (fun h => c.stackLink p ⟨work_inside c p h, held⟩)
      (fun h => c.outputLink p ⟨outLow p h, held⟩)).trans
      (capture_outside c p (fun h => c.stackLink p ⟨inside_parent c h, held⟩))
  have finish := finish c body.pointers body.live saved linkHeld
  have copyFact := own_copy_effect c body.pointers body.live
  have copyData := copy_grants c (copy_ready body.pointers body.live) 36 (by decide)
  have data : DataGrants c.authority (copyArgs ++ copy ++ returnCode 1160#64 7) s := by
    rw [data_grants_append, data_grants_append, execute_append]
    exact ⟨⟨⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, copyData⟩,
      leave_grants c copyFact.alive copyFact.savedSp⟩
  have stop : execute (copyArgs ++ copy ++ returnCode 1160#64 7) s = completed s := by
    rw [execute_append, execute_append]; rfl
  have finalPlaced : Placed c.cpu s c.authority := placed.of_cells c.codeValid (by
    intro i p codeHit
    apply body.outside p
    · exact fun h => c.stackCode i p ⟨child_inside c p h, codeHit⟩
    · exact fun h => c.stackCode i p ⟨work_inside c p h, codeHit⟩
    · exact fun h => c.outputCode i p ⟨outLow p h, codeHit⟩)
  obtain ⟨tail, ret⟩ := fragment_replay fragments.2.2 body.cursor (finalPlaced.image .wrapper)
    (finalPlaced.exec .wrapper) data (stop.symm ▸ finish.live)
  rw [stop] at ret
  have exitPath : Path c.cpu c.authority s tail (completed s) := by
    simpa only [List.append_nil] using Path.localSegment (wrapper_replay ret (by decide +kernel)) (.nil _)
  have entire := entryPath.append (body.path.append exitPath)
  have semantic : Flow (layout c.cpu) plan (byteView (captureState c.cpu).mem) (byteView s.mem) := by
    have stagesMap : stages.map Prod.fst = plan := rfl
    simpa only [stagesMap] using body.flow
  have value := flow_result (valid_layout c) semantic
  have leftInput : element (byteView (captureState c.cpu).mem) (layout c.cpu).left =
      element (byteView c.cpu.mem) (layout c.cpu).left := by
    unfold element
    have lo : readFp6 (byteView (captureState c.cpu).mem) (layout c.cpu).left =
        readFp6 (byteView c.cpu.mem) (layout c.cpu).left := by simpa [coefficientAt] using left 0
    have hi : readFp6 (byteView (captureState c.cpu).mem) ((layout c.cpu).left + 288#64) =
        readFp6 (byteView c.cpu.mem) ((layout c.cpu).left + 288#64) := left 1
    rw [lo, hi]
  have rightInput : element (byteView (captureState c.cpu).mem) (layout c.cpu).right =
      element (byteView c.cpu.mem) (layout c.cpu).right := by
    unfold element
    have lo : readFp6 (byteView (captureState c.cpu).mem) (layout c.cpu).right =
        readFp6 (byteView c.cpu.mem) (layout c.cpu).right := by simpa [coefficientAt] using right 0
    have hi : readFp6 (byteView (captureState c.cpu).mem) ((layout c.cpu).right + 288#64) =
        readFp6 (byteView c.cpu.mem) ((layout c.cpu).right + 288#64) := right 1
    rw [lo, hi]
  rw [leftInput, rightInput] at value
  refine ⟨_, _, entire, ⟨?_, finish.ret, finish.stack, finish.live, finish.saved, entire.platform, ?_⟩, ?_⟩
  · rw [finish.committed]
    exact (commit_value (valid_layout c) (byteView s.mem)).trans value
  · intro p w e
    apply byte_from_cells
    rw [finish.committed]
    exact (copied_outside _ _ _ 36 (high_valid c) p (fun h => e (high_inside c p h))).trans
      ((body.outside p (fun h => w (child_inside c p h)) (fun h => w (work_inside c p h)) (fun h => e (outLow p h))).trans
        (capture_outside c p (fun h => w (inside_parent c h))))
  · exact ⟨head, middle, tail, s, entry, body.trace, ret, body.cursor, body.pointers, body.live, finish, rfl⟩

end Crypto.BlsFp12Mul.X86_64
