import Proofs.BlsFp2Inverse.ARMInverseStage
import Proofs.BlsFp2Inverse.ARMScalar
import Proofs.BlsFp2Inverse.ARMMemoryFlow

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.Poly1305.ARM64 (local_keeps_read)

theorem keeps_read {ι : Type} {images : ι → Program} {s out : State} {events : List InstructionObservation}
    (path : LinkedExecution images s events out) (p : Address) (n : Nat)
    (can : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  induction path with
  | nil => exact can
  | @step before after instruction routine actions allow live fetched fromMem rest ih =>
    apply ih
    cases allow with
    | localStep admissible => exact local_keeps_read instruction admissible _ _ _ can
    | call => exact can
    | pure effects => rwa [effects.keepsMemory]

theorem keeps_write {ι : Type} {images : ι → Program} {s out : State} {events : List InstructionObservation}
    (path : LinkedExecution images s events out) (p : Address) (n : Nat)
    (can : s.mem.canWrite p n = true) : out.mem.canWrite p n = true := by
  simp only [Arm64.Memory.canWrite, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions] at *
  exact can

theorem context_after {base : Address} {c : Invocation base} {s out : State} {events : List InstructionObservation}
    (ctx : CallContext c s) (path : LinkedExecution (imageAt base) s events out)
    (same : ∀ p, constantsMember base p → out.mem.cells p = s.mem.cells p) : CallContext c out :=
  ⟨fun i => path.keeps_code (ctx.loaded i), fun p h => keeps_read path p 1 (ctx.read p h),
    fun p h => keeps_write path p 1 (ctx.write p h), fun p h => (same p h).trans (ctx.const p h)⟩

theorem slot_nested_apart {base : Address} (c : Invocation base) (slot : Slot) (tracked : slot.tracked) :
    (slot.area (layout c.cpu)).Disjoint (nestedFrame c.cpu) := by
  intro p ⟨hit, inside⟩
  have area := slot_inside (valid_layout c) slot tracked p hit
  cases slot
  · exact c.inputStack p ⟨area, nested_inside c p inside⟩
  · exact nested_temporary_apart c p ⟨inside, area⟩
  · exact c.outputStack p ⟨area, nested_inside c p inside⟩

theorem value_at_tracked {l : Layout} {m : Arm64.Memory} {slot : Slot} (tracked : slot.tracked) :
    valueAt l m slot = fieldValue m (slot.area l).base := by
  rw [valueAt, if_pos tracked]

structure Stage {base : Address} (c : Invocation base) (site : Site) (before after : State) : Prop where
  pointers : Pointers c.cpu after
  context : CallContext c after
  pc : after.pc = base + BitVec.ofNat 64 (site.armOffset + 4)
  live : after.status = .Running
  kept : Kept before after
  transaction : MemoryStep (layout c.cpu) (nestedFrame c.cpu) site before.mem after.mem

theorem inverse_memory {base : Address} (c : Invocation base) {current out : State}
    (held : Pointers c.cpu current) (r : InverseResult (entered .invertNorm current) out) :
    MemoryStep (layout c.cpu) (nestedFrame c.cpu) .invertNorm current.mem out.mem := by
  have args := invertNorm_args held
  have effect := arguments_effect .invertNorm current
  have dest : (Slot.area (layout c.cpu) (.temporary 0)).base =
      (inverseOutput (entered .invertNorm current)).base := by
    change (layout c.cpu).temporary + 0#64 = (entered .invertNorm current).readReg64 .x1
    rw [BitVec.add_zero, args.2]
  have value := r.value
  change fieldValue out.mem (inverseOutput (entered .invertNorm current)).base =
    scalarInverse (Crypto.BlsFpInverse.ARM64.Standard.inputValue (entered .invertNorm current)) at value
  rw [← dest, inverse_input_value held] at value
  have output : inverseOutput (entered .invertNorm current) = (Slot.temporary 0).area (layout c.cpu) := by
    change (⟨(entered .invertNorm current).readReg64 .x1, 48⟩ : Region) =
      ⟨(layout c.cpu).temporary + 0#64, 48⟩
    rw [args.2, BitVec.add_zero]
  have spill : inverseFrame (entered .invertNorm current) = nestedFrame c.cpu := by
    have stack := (entered_pointers held .invertNorm).stack
    unfold inverseFrame Crypto.BlsFpInverse.ARM64.Standard.frame nestedFrame frame
    rw [stack, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    change (⟨c.cpu.sp - 128#64 - 1040#64, 1040⟩ : Region) = ⟨c.cpu.sp - 1168#64, 1040⟩
    rw [BitVec.sub_sub]
    rfl
  refine ⟨?_, ?_⟩
  · change fieldValue out.mem (Slot.area (layout c.cpu) (.temporary 0)).base =
      scalarInverse (valueAt (layout c.cpu) current.mem (.output 0))
    rw [value_at_tracked (by decide : (Slot.output 0).tracked)]
    simpa [Slot.area, outputArea, Crypto.HMACSHA256.regionSlice] using value
  · intro p outside spillOut
    have kept := r.frame p (fun hit => spillOut (spill ▸ hit)) (fun hit => outside (output ▸ hit))
    rw [effect.memory] at kept
    exact kept

theorem finish_inverse {base : Address} (c : Invocation base) {current out : State}
    (held : Pointers c.cpu current) (ctx : CallContext c current)
    (pc : current.pc = base + BitVec.ofNat 64 (setupOffset .invertNorm))
    {events : List InstructionObservation} (run : LinkedExecution (imageAt base) current events out)
    (result : InverseResult (entered .invertNorm current) out) : Stage c .invertNorm current out := by
  have keep := inverse_memory c held result
  have ptrs := entered_pointers held .invertNorm
  have after := context_after ctx run (fun p constant => keep.frame p (fun hit =>
    c.noConstantWrite p (.inr (temporary_inside c p
      (slot_inside (valid_layout c) (.temporary 0) (by decide) p hit))) constant)
    (fun hit => c.noConstantWrite p (.inr (nested_inside c p hit)) constant))
  exact ⟨⟨result.input.trans ptrs.input, result.output.trans ptrs.output,
    result.stack.trans ptrs.stack⟩, after, result.returns.trans (callee_pc .invertNorm pc).2, result.live,
    (arguments_kept .invertNorm current).trans result.kept, keep⟩

theorem inverse_stage_result {base : Address} (c : Invocation base) {current : State}
    (held : Pointers c.cpu current) (ctx : CallContext c current)
    (pc : current.pc = base + BitVec.ofNat 64 (setupOffset .invertNorm))
    (live : current.status = .Running) (canonical : fieldValue current.mem (layout c.cpu).output < modulus) :
    ∃ out trace, LinkedExecution (imageAt base) current trace out ∧ Stage c .invertNorm current out := by
  obtain ⟨out, trace, run, result⟩ := inverse_stage c held ctx pc live canonical
  exact ⟨out, trace, run, finish_inverse c held ctx pc run result⟩

end Crypto.BlsFp2Inverse.ARM64
