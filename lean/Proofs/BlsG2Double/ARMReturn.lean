import Proofs.BlsG2Double.ARMTail

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Double.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (selectMemory)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted addImm)
open Crypto.BlsFp12Conjugate (copiedRegion slice slices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word
  writeWords_outside writeWords_canRead)

def finished (s : Arm64.State) := runDecoded release (emitted s)

structure ReturnFacts (initial out : Arm64.State) : Prop where
  returns : out.pc = initial.readReg64 .lr
  stack : out.sp = initial.sp
  live : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  saved : ∀ i : Fin 4, out.readReg64 (savedReg i.val) = initial.readReg64 (savedReg i.val)

def released (s : State) : Address := s.sp + 480#64

def restored (s : State) : State :=
  let saved := released s
  s.writeReg64 .x0 0
    |>.writeReg64 .x19 (s.mem.read64 (saved + 16#64))
    |>.writeReg64 .x20 (s.mem.read64 (saved + 24#64))
    |>.writeReg64 .x29 (s.mem.read64 saved)
    |>.writeReg64 .lr (s.mem.read64 (saved + 8#64))
    |>.writeReg64 .sp (saved + 32#64)
    |>.setPC (s.mem.read64 (saved + 8#64))

theorem restored_saved (s : State) (i : Fin 4) :
    (restored s).readReg64 (savedReg i.val) = s.mem.read64 (released s + BitVec.ofNat 64 ((8 : Nat) * i.val)) := by
  fin_cases i <;>
    simp (config := {decide := true}) [restored, savedReg, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x19, Reg.x20, Reg.x29, Reg.lr]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem leave_effect (s : State) (aligned : released s &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 4, s.mem.canRead (released s + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true) :
    runDecoded release s = restored s := by
  have r0 : s.mem.canRead (released s) 8 = true := by simpa using readable ⟨0, by decide⟩
  have r1 : s.mem.canRead (released s + 8#64) 8 = true := readable ⟨1, by decide⟩
  have r2 : s.mem.canRead (released s + 16#64) 8 = true := readable ⟨2, by decide⟩
  have r3 : s.mem.canRead (released s + 24#64) 8 = true := readable ⟨3, by decide⟩
  unfold released at aligned r0 r1 r2 r3
  have r1' : s.mem.canRead (s.sp + 488#64) 8 = true := by simpa [BitVec.add_assoc] using r1
  have r2' : s.mem.canRead (s.sp + 496#64) 8 = true := by simpa [BitVec.add_assoc] using r2
  have r3' : s.mem.canRead (s.sp + 504#64) 8 = true := by simpa [BitVec.add_assoc] using r3
  simp (config := {decide := true, maxDischargeDepth := 64}) [release, runDecoded, restored, released,
    execInstWithSvc, execAddSubImm, evalAddSub, execLdp, State.writeReg, execMoveWide,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized,
    State.readReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.spAligned,
    Reg.x19, Reg.x20, Reg.x29, Reg.lr, Reg.x0, RegFile.read, RegFile.write,
    addImm, addWithCarry64_add, BitVec.add_assoc, aligned, r0, r1', r2', r3']

private theorem saved_aligned (sp : Word) (h : sp &&& 15#64 = 0#64) :
    (sp-32#64) &&& 15#64 = 0#64 := by
  exact aligned_sub sp 32#64 h (by decide +kernel)

private theorem return_from_emission {base : Word} (c : Invocation base) {s selected : Arm64.State}
    (atTail : AtWrapper base c.cpu s 340)
    (arithmetic : PlanExecution (layout c.cpu) stages (captured c.cpu).mem s.mem)
    (copied : Emission (layout c.cpu) s selected) :
    ReturnFacts c.cpu (runDecoded release selected) ∧ (runDecoded release selected).mem = selected.mem := by
  have sp : selected.sp + 480#64 = c.cpu.sp - 32#64 := by
    rw [copied.stack, atTail.pointers.work, layout]
    bv_omega
  have aligned : ((selected.sp + (480#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change ((selected.sp + 480#64) &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (saved_aligned _ (beq_iff_eq.mp c.aligned))
  have readable (i : Fin 4) :
      selected.mem.canRead (selected.sp + (480#12).zeroExtend 64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true := by
    change selected.mem.canRead (selected.sp + 480#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true
    rw [sp, copied.memory, selectMemory]
    apply writeWords_canRead
    apply atTail.context.readable
    exact caller_region_read _ _ (saved_valid c) (fun p hit => c.readStack p (saved_inside c p hit)) _ _
      (by change _ ≤ 32; have := i.isLt; omega)
  have body : runDecoded release selected = restored selected :=
    leave_effect selected (beq_iff_eq.mp aligned) readable
  have holds (i : Fin 4) :
      selected.mem.read64 (released selected + BitVec.ofNat 64 ((8 : Nat) * i.val)) =
      c.cpu.readReg64 (savedReg i.val) := by
    rw [released, sp]
    apply Eq.trans (b := (savedMemory c.cpu).read64 (c.cpu.sp-32#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)))
    · apply read64_eq_of_cells
      intro j
      let p := (c.cpu.sp-32#64) + BitVec.ofNat 64 ((8 : Nat) * i.val) + BitVec.ofNat 64 j.val
      have inSaved : (savedRegion c.cpu).Contains p := by
        change (savedRegion c.cpu).Contains ((savedRegion c.cpu).base + BitVec.ofNat 64 ((8 : Nat) * i.val) + BitVec.ofNat 64 j.val)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ (saved_valid c) _ (by change (8 : Nat) * i.val+j.val < 32; have := i.isLt; have := j.isLt; omega)
      have noOutput : ¬(pointRegion (layout c.cpu).destination).Contains p :=
        fun h => c.stackOutput p ⟨saved_inside c p inSaved, h⟩
      have noSpill : ¬(layout c.cpu).spill.Contains p := by
        rw [saved_slice] at inSaved
        rw [spill_slice]
        exact fun h => slices_disjoint _ 0 384 864 32 c.stackValid (by decide)
          (by change 896 ≤ 896; decide) (by decide) (by decide) p ⟨h, inSaved⟩
      have noWork : ¬(workRegion (layout c.cpu)).Contains p := by
        rw [saved_slice] at inSaved
        rw [work_slice]
        exact fun h => slices_disjoint _ 384 480 864 32 c.stackValid (by decide)
          (by change 896 ≤ 896; decide) (by decide) (by decide) p ⟨h, inSaved⟩
      change selected.mem.cells p = _
      rw [copied.memory, selectMemory]
      have write := writeWords_outside s.mem (layout c.cpu).destination
        (BlsG1Double.selectWord s.mem (layout c.cpu).source (computedBase (layout c.cpu))
          (zeroPair (inputValue (layout c.cpu) s.mem 2))) 36 p (caller_outside_delta _ c.outputValid _ noOutput)
      exact write.trans ((arithmetic.outside (layout_valid c) p noSpill noWork).trans
        (congrArg (fun mem : Arm64.Memory => mem.cells p) (capture_spec c).memory))
    · rw [saved_memory_formula]
      exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [body]
  · exact holds 1
  · change released selected + 32#64 = c.cpu.sp
    rw [released, sp, BitVec.sub_add_cancel]
  · exact copied.running.trans atTail.live
  · rfl
  · exact fun i => (restored_saved _ i).trans (holds i)
  · rfl

theorem returned {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 340)
    (arithmetic : PlanExecution (layout c.cpu) stages (captured c.cpu).mem s.mem) :
    ReturnFacts c.cpu (finished s) ∧ (finished s).mem = (emitted s).mem :=
  return_from_emission c atTail arithmetic (emission c atTail)

theorem return_path {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 340)
    (arithmetic : PlanExecution (layout c.cpu) stages (captured c.cpu).mem s.mem)
    (loaded : ImagesLoaded base (emitted s)) :
    ∃ trace, Replay (Image.wrapper.program base) (emitted s) release trace (finished s) ∧
      LinkedExecution base (emitted s) trace (finished s) := by
  have location : (emitted s).pc = base + BitVec.ofNat 64 468 := by
    rw [(emission c atTail).pc, atTail.pc, BitVec.add_assoc]; rfl
  have check := scalar_fragments.2.2.2.2.2
  obtain ⟨trace, walked⟩ := fragment_replay check location (loaded .wrapper) (returned c atTail arithmetic).1.live
  exact ⟨trace, walked, replay_linked (routine := .wrapper) walked (checkStraightLine_permitted check)⟩

end Crypto.BlsG2Double.ARM64
