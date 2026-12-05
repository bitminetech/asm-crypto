import Proofs.BlsFp2MulFp.ARMBody

namespace Crypto.BlsFp2MulFp.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister restored_register return_code restoreCode read64_eq_of_cells writeWords_word)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp2Mul (fieldRegion pairRegion coeffs)

def complete (s : Arm64.State) : Arm64.State := runDecoded (restoreCode 96#64) (afterBody s)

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
    change RegisterFrame keepPlatform _ (runDecoded BlsFpMul.ARM64.code _)
    apply decoded_register_frame
    cases site <;> decide +kernel
  exact (args.trans link).trans leaf

theorem complete_platform (s : Arm64.State) : RegisterFrame keepPlatform s (complete s) := by
  have head : RegisterFrame keepPlatform s (captured s) := decoded_register_frame _ _ s (by decide +kernel)
  have tail : RegisterFrame keepPlatform (afterBody s) (complete s) :=
    decoded_register_frame _ _ (afterBody s) (by decide +kernel)
  exact ((head.trans (stage_platform .low _)).trans (stage_platform .high _)).trans tail

private theorem body_cells {base : Word} (c : Invocation base) (b : Body c) (p : Word)
    (noSpill : ¬ (layout c.cpu).spill.Contains p)
    (noWrite : ∀ site : Site, ¬(fieldRegion ((Destination site).base (layout c.cpu))).Contains p) :
    (afterBody c.cpu).mem.cells p = (captured c.cpu).mem.cells p := by
  have step (site : Site) {s t : Arm64.Memory} (run : ScalarStep (layout c.cpu) site.index s t) :
      t.cells p = s.cells p := (run.writes.outside p (noWrite site)).trans (run.spill p noSpill)
  exact (step .high b.high.scalar).trans (step .low b.low.scalar)

set_option maxRecDepth 19000 in
set_option maxHeartbeats 2000000 in
theorem saved_bytes {base : Word} (c : Invocation base) (b : Body c) (i : Fin 12) :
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
      exact Crypto.BlsFp12Conjugate.slices_disjoint (stack c.cpu) 0 32 32 96 c.stackValid
        (by decide) (by change _ ≤ 128; decide) (by decide) (by decide) p ⟨touched, held⟩
    · intro site touched
      exact c.stackOutput p ⟨saved_inside c p held, field_in_scope c (Destination site) p touched⟩
  rw [words, (captured_facts c).memory, frameMem]
  exact writeWords_word c.cpu.mem (c.cpu.sp - 96#64) (fun k => c.cpu.readReg64 (savedRegister k))
    12 i.val i.isLt (by decide)

structure NativeResult {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : (coeffs out.mem (layout c.cpu).output).values = reference (coeffs c.cpu.mem (layout c.cpu).input).bytes
    (BlsFpNeg.ARM64.readWords c.cpu.mem (layout c.cpu).scalar).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : RegisterFrame keepPlatform c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

structure CallRun (base : Word) (s : Arm64.State) (events : List InstructionObservation) : Prop where
  spec : ∃ body endObs, BodyRun base s body ∧
    Replay (Image.wrapper.program base) (afterBody s) (restoreCode 96#64) endObs (complete s) ∧
    events = body ++ endObs

set_option maxRecDepth 19000 in
set_option maxHeartbeats 7500000 in
private theorem return_facts {base : Word} (c : Invocation base) (ready : Arm64.State)
    (released : ready.sp = c.cpu.sp - 96#64) (context : Context base c.cpu ready)
    (live : ready.status = .Running)
    (savedBytes : ∀ i : Fin 12, ready.mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val)) :
    let out := runDecoded (restoreCode 96#64) ready
    out.mem = ready.mem ∧ out.status = .Running ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
      ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) := by
  have align : ready.spAligned = true := by
    change (ready.sp &&& 15#64 == 0#64) = true
    rw [released, c.saveAligned]
    rfl
  have readable : ∀ i : Fin 12, ready.mem.canRead
      (ready.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [released]
    apply context.readable
    rw [← frame_eq]
    exact caller_region_read _ _ (save_valid c) (fun p h => c.readStack p (saved_inside c p h)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have returned := return_code ready 96#64 align readable
  have saved (i : Fin 12) : ready.mem.read64
      (ready.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) := by
    rw [released]
    exact savedBytes i
  rw [returned]
  refine ⟨rfl, live, saved 1, ?_, fun i => (restored_register _ _ i).trans (saved i)⟩
  change ready.sp + 96#64 = c.cpu.sp
  rw [released, BitVec.sub_add_cancel]

set_option maxRecDepth 19000 in
set_option maxHeartbeats 7500000 in
theorem full_run {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution base c.cpu events (complete c.cpu) ∧ NativeResult c (complete c.cpu) ∧ CallRun base c.cpu events := by
  obtain ⟨_, path, ⟨body⟩, bodyRun⟩ := run_body c
  obtain ⟨sameMem, living, pc, sp, regs⟩ := return_facts c (afterBody c.cpu) body.high.pointers.stack
    body.high.context body.high.live (saved_bytes c body)
  change (complete c.cpu).mem = (afterBody c.cpu).mem at sameMem
  change (complete c.cpu).status = .Running at living
  obtain ⟨_, epilogue⟩ := fragment_replay wrapper_fragments.2 body.high.pc (body.high.loaded .wrapper) living
  have endPath := replay_linked (routine := .wrapper) epilogue (checkStraightLine_permitted wrapper_fragments.2)
  refine ⟨_, path.append endPath, ⟨?_, pc, sp, living, regs, complete_platform _, ?_⟩,
    ⟨_, _, bodyRun, epilogue, rfl⟩⟩
  · rw [sameMem]; exact body_value c body
  · intro p _ outside
    rw [sameMem]
    apply (body_cells c body p (fun h => outside (.inr (spill_inside c p h))) ?_).trans
    · exact capture_outside c p (fun h => outside (.inr (saved_inside c p h)))
    · intro site touched
      exact outside (.inl (field_in_scope c (Destination site) p touched))

end Crypto.BlsFp2MulFp.ARM64
