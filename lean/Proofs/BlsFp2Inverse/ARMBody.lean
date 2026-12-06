import Proofs.BlsFp2Inverse.ARMScalarStage
import Proofs.BlsFpToBytes.ARMEntry

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

theorem saved_frame_base (s : State) : (savedFrame s).base = s.sp - 32#64 := by
  unfold savedFrame frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem saved_frame_valid {base : Address} (c : Invocation base) : (savedFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1136 + 32 ≤ 1168; decide)

theorem saved_frame_inside {base : Address} (c : Invocation base) (p : Address)
    (hit : (savedFrame c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1136 + 32 ≤ 1168; decide) p hit

def savedReg (i : Nat) : Reg :=
  if i = 0 then .x29 else if i = 1 then .lr else if i = 2 then .x19 else .x20

theorem saved_memory_formula (s : State) :
    savedMemory s = writeWords s.mem (s.sp - 32#64) (fun i => s.readReg64 (savedReg i)) 4 := by
  simp (config := {decide := true}) only [savedMemory, writeWords, savedReg, if_pos, if_neg,
    show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]

theorem saved_memory_outside {base : Address} (c : Invocation base) (p : Address)
    (outside : ¬(savedFrame c.cpu).Contains p) :
    (savedMemory c.cpu).cells p = c.cpu.mem.cells p := by
  have safe := caller_outside_delta _ (saved_frame_valid c) p outside
  rw [saved_frame_base] at safe
  rw [saved_memory_formula]
  exact writeWords_outside _ _ _ _ _ safe

def initialContext {base : Address} (c : Invocation base) : CallContext c c.cpu :=
  ⟨c.loaded, fun _ h => h, fun _ h => h, fun _ _ => rfl⟩

theorem start_body {base : Address} (c : Invocation base) :
    ∃ trace, LinkedExecution (imageAt base) c.cpu trace (captured c.cpu) ∧
      Captured c.cpu (captured c.cpu) ∧ CallContext c (captured c.cpu) := by
  have aligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 32#64 (eq_of_beq c.alignedSP) (by decide)
  have writes (i : Fin 4) :
      c.cpu.mem.canWrite (c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← saved_frame_base]
    exact caller_region_write _ _ (saved_frame_valid c)
      (fun p inside => c.writeStack p (saved_frame_inside c p inside)) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  have effects := enter_effect c.cpu c.alignedSP aligned writes
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨trace, _, run⟩ := wrapper_fragment enter_checked pc (c.loaded .wrapper) (effects.live.trans c.live)
  refine ⟨trace, run, effects, context_after (initialContext c) run ?_⟩
  intro p constant
  rw [effects.memory]
  exact saved_memory_outside c p (fun h => c.noConstantWrite p (.inr (saved_frame_inside c p h)) constant)

theorem Stage.values {base : Address} {c : Invocation base} {site : Site} {before after : State}
    (step : Stage c site before after) :
    CallValues site (valueAt (layout c.cpu) before.mem) (valueAt (layout c.cpu) after.mem) :=
  memory_step_values (valid_layout c) (slot_nested_apart c) step.transaction

theorem Stage.canonical {base : Address} {c : Invocation base} {site : Site} {before after : State}
    (step : Stage c site before after) : valueAt (layout c.cpu) after.mem site.destination < modulus :=
  step.values.value.symm ▸ value_canonical site (valueAt (layout c.cpu) before.mem)

theorem body_run {base : Address} (c : Invocation base) {s : State}
    (held : Pointers c.cpu s) (ctx : CallContext c s)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset .squareReal)) (live : s.status = .Running)
    (x : valueAt (layout c.cpu) s.mem (.input 0) < modulus)
    (y : valueAt (layout c.cpu) s.mem (.input 48) < modulus) :
    ∃ out trace, LinkedExecution (imageAt base) s trace out ∧
      Pointers c.cpu out ∧ CallContext c out ∧ out.pc = base + 128#64 ∧ out.status = .Running ∧
      Kept s out ∧ MemoryRun (layout c.cpu) (nestedFrame c.cpu) s.mem sites out.mem := by
  obtain ⟨s₁, _, a, ar, _⟩ := multiply_stage c .squareReal rfl held ctx pc live x
  have cy : valueAt (layout c.cpu) s₁.mem (.input 48) < modulus :=
    (ar.values.others (.input 48) (by decide)).symm ▸ y
  obtain ⟨s₂, _, b, br, _⟩ := multiply_stage c .squareImag rfl ar.pointers ar.context ar.pc ar.live cy
  have left : valueAt (layout c.cpu) s₂.mem (.temporary 0) < modulus :=
    (br.values.others (.temporary 0) (by decide)).symm ▸ ar.canonical
  obtain ⟨s₃, _, m, mr, _⟩ := add_stage c br.pointers br.context br.pc br.live left br.canonical
  have norm : fieldValue s₃.mem (layout c.cpu).output < modulus := by
    have b := mr.canonical
    change valueAt (layout c.cpu) s₃.mem (.output 0) < modulus at b
    rw [value_at_tracked (by decide : (Slot.output 0).tracked)] at b
    simpa [Slot.area, outputArea, Crypto.HMACSHA256.regionSlice] using b
  obtain ⟨s₄, _, i, ir⟩ := inverse_stage_result c mr.pointers mr.context mr.pc mr.live norm
  obtain ⟨s₅, _, r, rr, _⟩ := multiply_stage c .real rfl ir.pointers ir.context ir.pc ir.live ir.canonical
  have inverse : valueAt (layout c.cpu) s₅.mem (.temporary 0) < modulus :=
    (rr.values.others (.temporary 0) (by decide)).symm ▸ ir.canonical
  obtain ⟨s₆, _, t, tr, _⟩ := multiply_stage c .imagMagnitude rfl rr.pointers rr.context rr.pc rr.live inverse
  obtain ⟨s₇, _, n, nr, _⟩ := negate_stage c tr.pointers tr.context tr.pc tr.live tr.canonical
  have walk := a.append (b.append (m.append (i.append (r.append (t.append n)))))
  exact ⟨s₇, _, walk, nr.pointers, nr.context, nr.pc, nr.live,
    ar.kept.trans (br.kept.trans (mr.kept.trans (ir.kept.trans (rr.kept.trans
      (tr.kept.trans nr.kept))))),
    .cons ar.transaction (.cons br.transaction (.cons mr.transaction (.cons ir.transaction
      (.cons rr.transaction (.cons tr.transaction (.cons nr.transaction (.done _)))))))⟩

end Crypto.BlsFp2Inverse.ARM64
