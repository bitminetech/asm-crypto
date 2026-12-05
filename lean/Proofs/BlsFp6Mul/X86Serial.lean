import Proofs.BlsFp6Mul.X86Stages
import Proofs.BlsFp6Mul.X86Tail

namespace Crypto.BlsFp6Mul.X86_64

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
  value : (readFp6 (byteView out.mem) (layout c.cpu).result).values =
    ethlibReference (readFp6 (byteView c.cpu.mem) (layout c.cpu).left).bytes
      (readFp6 (byteView c.cpu.mem) (layout c.cpu).right).bytes
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  sp : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(fullRegion (layout c.cpu).result).Contains p →
    out.mem.read p = c.cpu.mem.read p

structure Transcript (start out : Cpu) (a : Authority) (events : List Event) : Prop where
  route : ∃ head middle tail body,
    Crypto.P256.ModAdd.X86_64.Replay x86Instructions start.rip a start capture head (captureState start) ∧
    StagesTrace start a (captureState start) stages middle ∧
    Crypto.P256.ModAdd.X86_64.Replay x86Instructions start.rip a body (copyArgs ++ copy ++ returnCode 776#64 7) tail out ∧
    body.rip = start.rip + 601#64 ∧ Pointers start body ∧ body.ms = none ∧ Completed start body out ∧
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
    (∀ i, read (layout c.cpu) (byteView (captureState c.cpu).mem) (.left i) =
      coefficients (readFp6 (byteView c.cpu.mem) (layout c.cpu).left).bytes i) ∧
    (∀ i, read (layout c.cpu) (byteView (captureState c.cpu).mem) (.right i) =
      coefficients (readFp6 (byteView c.cpu.mem) (layout c.cpu).right).bytes i) := by
  have kept (op : Operand) (avoid : ∀ p, (BlsFp6Neg.fp2Region (op.resolve (layout c.cpu))).Contains p →
      ¬(parentSpill c.cpu).Contains p) :
      read (layout c.cpu) (byteView (captureState c.cpu).mem) op = read (layout c.cpu) (byteView c.cpu.mem) op := by
    apply congrArg BlsFp2Add.Coefficients.values
    exact fp2_bytes_agree _ _ (operand_valid (valid_layout c) op) (fun p z => capture_outside c p (avoid p z))
  exact ⟨fun i => (kept (.left i) (fun p h touch => c.stackLeft p
    ⟨inside_parent c touch, operand_inside (valid_layout c) (.left i) p h⟩)).trans (read_coefficients _ _ i),
    fun i => (kept (.right i) (fun p h touch => c.stackRight p
      ⟨inside_parent c touch, operand_inside (valid_layout c) (.right i) p h⟩)).trans (read_coefficients _ _ i)⟩

theorem parent_child_apart {base : Val} (c : Invocation base) :
    (parentSpill c.cpu).Disjoint (layout c.cpu).child := by
  rw [child_slice]
  exact fun p h => slices_disjoint (stack c.cpu) 0 320 1096 48 c.stackValid (by decide)
    (by change 1096+48 ≤ 1144; decide) (by decide) (by decide) p h.symm

theorem parent_work_apart {base : Val} (c : Invocation base) :
    (parentSpill c.cpu).Disjoint (workRegion (layout c.cpu)) := by
  rw [work_slice]
  exact fun p h => slices_disjoint (stack c.cpu) 320 768 1096 48 c.stackValid (by decide)
    (by change 1096+48 ≤ 1144; decide) (by decide) (by decide) p h.symm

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
    captured.pc can checked_bounds initialized_plan fragments.2.1
  have saved (p : Val) (held : (parentSpill c.cpu).Contains p) :
      (byteView s.mem).cells p = (byteView (pushedMemory c.cpu 6)).cells p :=
    (body.outside p (fun h => parent_child_apart c p ⟨held, h⟩)
      (fun h => parent_work_apart c p ⟨held, h⟩)).trans (congrArg (fun m => (byteView m).cells p) captured.mem)
  have linkHeld (p : Val) (held : (link c.cpu).Contains p) :
      (byteView s.mem).cells p = (byteView c.cpu.mem).cells p :=
    (body.outside p (fun h => c.stackLink p ⟨child_inside c p h, held⟩)
      (fun h => c.stackLink p ⟨work_inside c p h, held⟩)).trans
      (capture_outside c p (fun h => c.stackLink p ⟨inside_parent c h, held⟩))
  have finish := finish c body.pointers body.live saved linkHeld
  have copyFact := own_copy_effect c body.pointers body.live
  have copyData := copy_grants c (copy_ready body.pointers body.live) 36 (by decide)
  have data : DataGrants c.authority (copyArgs ++ copy ++ returnCode 776#64 7) s := by
    rw [data_grants_append, data_grants_append, execute_append]
    exact ⟨⟨⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, copyData⟩,
      leave_grants c copyFact.alive copyFact.savedSp⟩
  have stop : execute (copyArgs ++ copy ++ returnCode 776#64 7) s = completed s := by
    rw [execute_append, execute_append]; rfl
  obtain ⟨tail, ret⟩ := fragment_replay fragments.2.2 body.cursor (body.placed.image .wrapper)
    (body.placed.exec .wrapper) data (stop.symm ▸ finish.live)
  rw [stop] at ret
  have exitPath : Path c.cpu c.authority s tail (completed s) := by
    simpa only [List.append_nil] using Path.localSegment (wrapper_replay ret (by decide +kernel)) (.nil _)
  have entire := entryPath.append (body.path.append exitPath)
  have semantic : Flow (layout c.cpu) plan (byteView (captureState c.cpu).mem) (byteView s.mem) := by
    have stagesMap : stages.map Prod.fst = plan := by decide +kernel
    simpa only [stagesMap] using body.flow
  have value := flow_reference (valid_layout c) semantic _ _ c.leftCanonical c.rightCanonical left right
  refine ⟨_, _, entire, ⟨?_, finish.ret, finish.stack, finish.live, finish.saved, entire.platform, ?_⟩, ?_⟩
  · rw [finish.committed]
    exact value
  · intro p w e
    apply byte_from_cells
    rw [finish.committed]
    exact (copied_outside _ _ _ 36 c.outputValid p e).trans
      ((body.outside p (fun h => w (child_inside c p h)) (fun h => w (work_inside c p h))).trans
        (capture_outside c p (fun h => w (inside_parent c h))))
  · exact ⟨head, middle, tail, s, entry, body.trace, ret, body.cursor, body.pointers, body.live, finish, rfl⟩

end Crypto.BlsFp6Mul.X86_64
