import Proofs.BlsFp2Inverse.RISCVStage

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsFp2Inverse.ARM64 (valueAt MemoryStep)
open Crypto.BlsFpInverse.RISCV64.Standard (native_serial native_permissions native_preserves_access)
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)

private theorem outside_child {base : Addr} {c : Invocation base} {entry : CPU} (here : InverseAt c entry)
    {p : Addr} (off : ¬(scope base c.cpu).exclusive p) :
    ¬(Crypto.BlsFpInverse.RISCV64.Standard.frame entry).Contains p ∧
      ¬(Crypto.BlsFpInverse.RISCV64.Standard.outputArea entry).Contains p :=
  ⟨fun h => off (inverse_writes here p (.inr h)), fun h => off (inverse_writes here p (.inl h))⟩

theorem inverse_context {base : Addr} {c : Invocation base}
    {entry out : CPU} {trace : List (List Access)} (ctx : Context c entry)
    (here : InverseAt c entry)
    (run : Crypto.BlsFpInverse.RISCV64.Standard.Native (inverseInvocation c entry here ctx) trace out) :
    Context c out := by
  have effect := native_serial run
  have off (p : Addr) (notExclusive : ¬(scope base c.cpu).exclusive p) : out.mem.cells p = entry.mem.cells p :=
    effect.frame p (outside_child here notExclusive).1 (outside_child here notExclusive).2
  have readonly (i : Image) (j : Nat) (fits : j < byteLength (codeBytes i) + 2) :
      out.mem.cells (codeBase base i + BitVec.ofNat 64 j) =
        entry.mem.cells (codeBase base i + BitVec.ofNat 64 j) := by
    let cell := codeBase base i + BitVec.ofNat 64 j
    have held := caller_region_contains_offset (codeArea base i) (c.placement i).window.noWrap j fits
    exact off cell (fun write => c.separated cell write (.inl ⟨i, held⟩))
  refine ⟨⟨?_, ?_⟩, fun p => (native_permissions run p).trans (ctx.permissions p),
    fun a permitted => native_preserves_access run a (ctx.permitted a permitted), ?_⟩
  · intro i j fits
    have cells := readonly i j (by omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ cells)).trans (ctx.mapped.encoded i j fits)
  · intro i
    exact (canExec_cells_eq _ _ _ _ (readonly i)).trans (ctx.mapped.executable i)
  · intro p value
    exact (off p (fun w => c.separated p w (.inr (.inl value)))).trans (ctx.constants p value)

theorem inverse_kept {base : Addr} {c : Invocation base} {entry out : CPU} {trace : List (List Access)}
    {ctx : Context c entry} {here : InverseAt c entry}
    (run : Crypto.BlsFpInverse.RISCV64.Standard.Native (inverseInvocation c entry here ctx) trace out) :
    Kept entry out := by
  have classify : ∀ r : Reg, r ∈ abiRegs → r = 3#5 ∨ r = 4#5 ∨
      ∃ i : Fin 13, (frameSlot i.val).register = r := by decide +kernel
  intro r present
  rcases classify r present with gp | tp | ⟨i, id⟩
  · exact run.platform r (.inl gp)
  · exact run.platform r (.inr tp)
  · rw [← id]
    exact (native_serial run).saved i

theorem inverse_memory {base : Addr} {c : Invocation base} {s out : CPU} {trace : List (List Access)}
    (ctx : Context c (entered .invertNorm s)) (here : InverseAt c (entered .invertNorm s))
    (regs : ChildRegisters .invertNorm base c.cpu s (entered .invertNorm s))
    (run : Crypto.BlsFpInverse.RISCV64.Standard.Native (inverseInvocation c _ here ctx) trace out) :
    MemoryStep (layout c.cpu) (nestedFrame c.cpu) .invertNorm s.mem out.mem := by
  let entry := entered .invertNorm s
  have effect := native_serial run
  have value := effect.value
  change (Crypto.BlsFpMul.RISCV64.readLimbs out.mem (Crypto.BlsFpInverse.RISCV64.Standard.outputArea entry).base).value =
    scalarInverse (Crypto.BlsFpInverse.RISCV64.Standard.inputValue entry) at value
  unfold Crypto.BlsFpInverse.RISCV64.Standard.inputValue at value
  rw [inverse_result here, inverse_source here, regs.memory, slot_value (.output 0) (by decide)] at value
  refine ⟨value, ?_⟩
  intro p dest clash
  have travel := effect.frame p (fun inside => clash (inverse_frame here ▸ inside))
    (fun inside => dest (inverse_result here ▸ inside))
  exact travel.trans (congrArg (fun m : Arm64.Memory => m.cells p) regs.memory)

theorem finish_inverse {base : Addr} {c : Invocation base} {s out : CPU} {trace : List (List Access)}
    (ready : Ready c .invertNorm s) (ctx : Context c (entered .invertNorm s))
    (here : InverseAt c (entered .invertNorm s))
    (regs : ChildRegisters .invertNorm base c.cpu s (entered .invertNorm s))
    (run : Crypto.BlsFpInverse.RISCV64.Standard.Native (inverseInvocation c _ here ctx) trace out) :
    Stage c .invertNorm s out := by
  have effect := native_serial run
  have keeps := (call_kept .invertNorm s).trans (inverse_kept run)
  exact ⟨⟨effect.stack.trans here.stack, (keeps 18 (by decide)).trans ready.pointers.input,
    (keeps 9 (by decide)).trans ready.pointers.output⟩,
    inverse_context ctx here run, effect.pc.trans here.link, keeps, inverse_memory ctx here regs run⟩

theorem inverse_canonical {base : Addr} {c : Invocation base} {s : CPU}
    (r : ChildRegisters .invertNorm base c.cpu s (entered .invertNorm s))
    (norm : valueAt (layout c.cpu) s.mem (.output 0) < modulus) :
    Crypto.BlsFpInverse.RISCV64.Standard.inputValue (entered .invertNorm s) < modulus := by
  have src : (entered .invertNorm s).reg 10#5 = ((Slot.output 0).area (layout c.cpu)).base := by
    simpa [Site.sources] using r.sources
  unfold Crypto.BlsFpInverse.RISCV64.Standard.inputValue Crypto.BlsFpInverse.RISCV64.Standard.inputArea
  change (Crypto.BlsFpMul.RISCV64.readLimbs (entered .invertNorm s).mem ((entered .invertNorm s).reg 10#5)).value < _
  rw [src, r.memory, slot_value (.output 0) (by decide)]
  exact norm

end Crypto.BlsFp2Inverse.RISCV64
