import Proofs.BlsFp2SquareStandard.ARMBody

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay callerLeave leave_caller releaseLocals fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister restored_register read64_eq_of_cells writeWords_word)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp2Mul (fieldRegion pairRegion coeffs)

def complete (s : Arm64.State) : Arm64.State := runDecoded (callerLeave 192) (afterBody s)

attribute [local irreducible] afterBody afterSum afterDifference afterCross afterReal resultState complete

def keepPlatform (n : Nat) := n == 18

theorem stage_platform (site : Site) (s : Arm64.State) : RegisterFrame keepPlatform s (resultState site s) := by
  have args : RegisterFrame keepPlatform s (stateArgs site s) := by
    apply decoded_register_frame
    cases site <;> decide +kernel
  have link : RegisterFrame keepPlatform (stateArgs site s) (entered site s) := by
    rw [entered, call, Crypto.Poly1305.ARM64.call_state]
    constructor
    · intro r keep
      have safe : r ≠ 30#5 := fun h => by subst r; contradiction
      simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, safe]
    · rfl
    · rfl
    · rfl
  have leaf : RegisterFrame keepPlatform (entered site s) (resultState site s) := by
    rw [resultState]
    apply decoded_register_frame
    cases site <;> decide +kernel
  exact (args.trans link).trans leaf

theorem complete_platform (s : Arm64.State) : RegisterFrame keepPlatform s (complete s) := by
  have head : RegisterFrame keepPlatform s (captured s) := decoded_register_frame _ _ s (by decide +kernel)
  have tail : RegisterFrame keepPlatform (afterBody s) (complete s) :=
    by unfold complete; exact decoded_register_frame _ _ (afterBody s) (by decide +kernel)
  have sum : RegisterFrame keepPlatform (captured s) (afterSum s) := by
    rw [afterSum]; exact stage_platform .sum _
  have diff : RegisterFrame keepPlatform (afterSum s) (afterDifference s) := by
    rw [afterDifference]; exact stage_platform .difference _
  have cross : RegisterFrame keepPlatform (afterDifference s) (afterCross s) := by
    rw [afterCross]; exact stage_platform .cross _
  have realPart : RegisterFrame keepPlatform (afterCross s) (afterReal s) := by
    rw [afterReal]; exact stage_platform .real _
  have imagPart : RegisterFrame keepPlatform (afterReal s) (afterBody s) := by
    rw [afterBody]; exact stage_platform .imaginary _
  exact (((((head.trans sum).trans diff).trans cross).trans realPart).trans imagPart).trans tail


private theorem field_contains {base : Word} (c : LocalInvocation base) (site : Site) (p : Word)
    (hit : (fieldRegion ((layout c.cpu).resolve site.arguments.result)).Contains p) :
    (stack c.cpu).Contains p ∨ (pairRegion (layout c.cpu).output).Contains p := by
  rw [(actual_windows _ site).1] at hit
  have whereAt := field_in_scope c (Destination site) p hit
  cases site
  · exact .inl (scratch_inside c p whereAt)
  · exact .inl (scratch_inside c p whereAt)
  · exact .inl (scratch_inside c p whereAt)
  · exact .inr whereAt
  · exact .inr whereAt

private theorem body_cells {base : Word} (c : LocalInvocation base) (b : Body c) (p : Word)
    (noSpill : ¬ (layout c.cpu).leafSpill.Contains p)
    (noWrite : ∀ site : Site, ¬(fieldRegion ((layout c.cpu).resolve site.arguments.result)).Contains p) :
    (afterBody c.cpu).mem.cells p = (captured c.cpu).mem.cells p := by
  have step (site : Site) {s t : Arm64.Memory} (run : ScalarStep site (layout c.cpu) s t) :
      t.cells p = s.cells p := (run.writes.outside p (noWrite site)).trans (run.spill p noSpill)
  exact ((((step .imaginary b.imaginary.scalar).trans (step .real b.real.scalar)).trans
    (step .cross b.cross.scalar)).trans (step .difference b.difference.scalar)).trans (step .sum b.sum.scalar)

set_option maxRecDepth 19000 in
set_option maxHeartbeats 2000000 in
theorem saved_bytes {base : Word} (c : LocalInvocation base) (b : Body c) (i : Fin 12) :
    (afterBody c.cpu).mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  have words : (afterBody c.cpu).mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      (captured c.cpu).mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells _
    intro j
    let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have held : (saveRegion c.cpu).Contains p := by
      dsimp [p]
      rw [← frame_eq c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (save_valid c) _ (by
        change _ < 96; have := i.isLt; have := j.isLt; omega)
    refine body_cells c b p ?_ ?_
    · intro touched
      rw [spill_region] at touched
      exact Crypto.BlsFp12Conjugate.slices_disjoint (stack c.cpu) 0 32 224 96 c.stackValid
        (by decide) (by change _ ≤ 320; decide) (by decide) (by decide) p ⟨touched, held⟩
    · intro site touched
      rw [(actual_windows _ site).1] at touched
      have whereAt := field_in_scope c (Destination site) p touched
      have scratch : ¬(Crypto.BlsFp2Mul.temporaryRegion (layout c.cpu).scratch).Contains p := by
        rw [scratch_region]
        intro h
        exact Crypto.BlsFp12Conjugate.slices_disjoint (stack c.cpu) 32 192 224 96 c.stackValid
          (by decide) (by change _ ≤ 320; decide) (by decide) (by decide) p ⟨h, held⟩
      cases site
      · exact scratch whereAt
      · exact scratch whereAt
      · exact scratch whereAt
      · exact c.stackOutput p ⟨saved_inside c p held, whereAt⟩
      · exact c.stackOutput p ⟨saved_inside c p held, whereAt⟩
  rw [words, (captured_facts c).memory, frameMem]
  exact writeWords_word c.cpu.mem (c.cpu.sp - 96#64) (fun k => c.cpu.readReg64 (savedRegister k))
    12 i.val i.isLt (by decide)

structure NativeResult {base : Word} (c : LocalInvocation base) (out : Arm64.State) : Prop where
  value : (coeffs out.mem (layout c.cpu).output).values = ethlibReference (coeffs c.cpu.mem (layout c.cpu).input).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  status : out.readReg64 .x0 = 0
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : RegisterFrame keepPlatform c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

structure CallRun (base : Word) (s : Arm64.State) (events : List InstructionObservation) : Prop where
  spec : ∃ body endObs, BodyRun base s body ∧
    Replay (Image.wrapper.program base) (afterBody s) (callerLeave 192) endObs (complete s) ∧
    events = body ++ endObs

private theorem completed_status {base : Word} (c : LocalInvocation base) (b : Body c) :
    (complete c.cpu).readReg64 .x0 = 0 := by
  have kept := decoded_register_frame (fun i => i == 0) (callerLeave 192) (afterBody c.cpu) (by decide +kernel)
  rw [complete]
  exact (kept.regs 0#5 (by decide)).trans b.imaginary.status

private def finishState (s : Arm64.State) := runDecoded (callerLeave 192) s

structure Epilogue (base : Word) (initial ready : Arm64.State) (endObs : List InstructionObservation) : Prop where
  replay : Replay (Image.wrapper.program base) ready (callerLeave 192) endObs (finishState ready)
  mem : (finishState ready).mem = ready.mem
  live : (finishState ready).status = .Running
  returns : (finishState ready).pc = initial.readReg64 .lr
  stack : (finishState ready).sp = initial.sp
  saved : ∀ i : Fin 12, (finishState ready).readReg64 (savedRegister i.val) =
    initial.readReg64 (savedRegister i.val)

private theorem epilogue_replay {base : Word} (initial ready : Arm64.State)
    (released : (releaseLocals ready 192).sp = initial.sp - 96#64)
    (aligned : (initial.sp - 96#64) &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, ready.mem.canRead
      (ready.sp + (192#12).zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (saved : ∀ i : Fin 12, ready.mem.read64 (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      initial.readReg64 (savedRegister i.val))
    (live : ready.status = .Running)
    (pc : ready.pc = base + BitVec.ofNat 64 (Site.imaginary.armOffset + 4))
    (loaded : (Image.wrapper.program base).CodeLoaded ready.mem) :
    ∃ endObs, Epilogue base initial ready endObs := by
  have align : ((ready.sp + (192#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change ((releaseLocals ready 192).sp &&& 15#64 == 0#64) = true
    rw [released, aligned]
    rfl
  have returned := leave_caller ready 192 align readable
  have savedAt (i : Fin 12) : (releaseLocals ready 192).mem.read64
      ((releaseLocals ready 192).sp + BitVec.ofNat 64 (8 * i.val)) = initial.readReg64 (savedRegister i.val) := by
    rw [released]
    exact saved i
  have living : (finishState ready).status = .Running := by
    rw [finishState, returned]; exact live
  obtain ⟨endObs, epilogue⟩ := fragment_replay wrapper_fragments.2 pc loaded living
  refine ⟨endObs, ⟨epilogue, ?_, living, ?_, ?_, ?_⟩⟩
  · rw [finishState, returned]; rfl
  · rw [finishState, returned]; exact savedAt 1
  · rw [finishState, returned]
    change (releaseLocals ready 192).sp + 96#64 = initial.sp
    rw [released, BitVec.sub_add_cancel]
  · intro i
    rw [finishState, returned]
    exact (restored_register _ _ i).trans (savedAt i)

private theorem checked_epilogue {base : Word} (c : LocalInvocation base) (body : Body c) :
    ∃ endObs, Epilogue base c.cpu (afterBody c.cpu) endObs := by
  have released : (releaseLocals (afterBody c.cpu) 192).sp = c.cpu.sp - 96#64 := by
    change (afterBody c.cpu).sp + 192#64 = _
    rw [body.imaginary.pointers.scratch]
    change c.cpu.sp - 288#64 + 192#64 = c.cpu.sp - 96#64
    bv_omega
  apply epilogue_replay _ _ released c.saveAligned _ (saved_bytes c body)
    body.imaginary.live body.imaginary.pc (body.imaginary.loaded .wrapper)
  intro i
  change (afterBody c.cpu).mem.canRead ((releaseLocals (afterBody c.cpu) 192).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rw [released]
  apply body.imaginary.context.readable
  rw [← frame_eq]
  exact caller_region_read _ _ (save_valid c) (fun p h => c.readStack p (saved_inside c p h)) _ _
    (by change _ ≤ 96; have := i.isLt; omega)

private theorem complete_finish (s : Arm64.State) : complete s = finishState (afterBody s) := by
  unfold complete finishState
  rfl

private theorem preserved_memory {base : Word} (c : LocalInvocation base) (body : Body c)
    {endObs : List InstructionObservation} (ep : Epilogue base c.cpu (afterBody c.cpu) endObs) (p : Word)
    (outside : ¬(scopeAt base c.cpu).exclusive p) :
    (complete c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [complete_finish, ep.mem]
  apply (body_cells c body p (fun h => outside (.inr (spill_inside c p h))) ?_).trans
  · exact capture_outside c p (fun h => outside (.inr (saved_inside c p h)))
  · intro site touched
    rcases field_contains c site p touched with stack | output
    · exact outside (.inr stack)
    · exact outside (.inl output)

theorem full_run {base : Word} (c : LocalInvocation base) :
    ∃ events, Path base c.cpu events (complete c.cpu) ∧ NativeResult c (complete c.cpu) ∧ CallRun base c.cpu events ∧
      (∀ p, ¬(scopeAt base c.cpu).exclusive p →
        (complete c.cpu).mem.cells p = c.cpu.mem.cells p) := by
  obtain ⟨startObs, path, ⟨body⟩, bodyRun⟩ := run_body c
  obtain ⟨endObs, epilogue⟩ := checked_epilogue c body
  have endPath := replay_linked (routine := .wrapper) epilogue.replay (checkStraightLine_permitted wrapper_fragments.2)
  have validMemory := preserved_memory c body epilogue
  have numeric : (coeffs (complete c.cpu).mem (layout c.cpu).output).values =
      ethlibReference (coeffs c.cpu.mem (layout c.cpu).input).bytes := by
    rw [complete_finish, epilogue.mem]
    exact body_value c body
  have result : NativeResult c (complete c.cpu) := by
    refine ⟨numeric, ?_, ?_, ?_, completed_status c body, ?_, complete_platform _, fun p _ => validMemory p⟩
    · rw [complete_finish]; exact epilogue.returns
    · rw [complete_finish]; exact epilogue.stack
    · rw [complete_finish]; exact epilogue.live
    · rw [complete_finish]; exact epilogue.saved
  have linked : Path base (afterBody c.cpu) endObs (complete c.cpu) := by
    rw [complete_finish]; exact endPath
  have replay : Replay (Image.wrapper.program base) (afterBody c.cpu) (callerLeave 192) endObs (complete c.cpu) := by
    rw [complete_finish]; exact epilogue.replay
  exact ⟨startObs ++ endObs, path.append linked, result, ⟨_, _, bodyRun, replay, rfl⟩, validMemory⟩

end Crypto.BlsFp2SquareStandard.ARM64
