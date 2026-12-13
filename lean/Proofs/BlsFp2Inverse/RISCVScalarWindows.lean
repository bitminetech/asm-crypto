import Proofs.BlsFp2Inverse.RISCVNative
import Proofs.BlsFp2Square.RISCVScalarResult

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp2Square.RISCV64 (ReadWindow WriteWindow)


def leftSlot (site : Site) : Slot := site.sources.headD (.input 0)
def rightSlot (site : Site) : Slot := (site.sources.drop 1).headD (.input 0)

theorem binary_sites (site : Site) (kind : site.operation = .multiply ∨ site.operation = .add) :
    leftSlot site ∈ site.sources ∧ rightSlot site ∈ site.sources := by
  cases site <;> simp [Site.operation, Site.sources, leftSlot, rightSlot] at kind ⊢

structure BinaryOperands (site : Site) (initial entry : CPU) : Prop where
  result : entry.reg 12 = (site.destination.area (layout initial)).base
  left : entry.reg 10 = ((leftSlot site).area (layout initial)).base
  right : entry.reg 11 = ((rightSlot site).area (layout initial)).base
  stack : entry.reg 2 = (layout initial).temporary

theorem binary_operands {base : Addr} {site : Site} {initial before entry : CPU}
    (kind : site.operation = .multiply ∨ site.operation = .add)
    (regs : ChildRegisters site base initial before entry) : BinaryOperands site initial entry := by
  have dst := regs.dest
  have src := regs.sources
  have sp := regs.stack
  cases site <;> simp [Site.operation] at kind
  all_goals
    simp [Site.sources] at src
    exact ⟨dst, src.1, src.2, sp⟩

theorem ranged_slot {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (slot : Slot) (known : slot.tracked) :
    ReadWindow (slot.area (layout c.cpu)) s.mem := by
  intro off align range
  exact ctx.permitted _ (read_slot c slot known off align range)

theorem ranged_destination {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (site : Site) :
    WriteWindow (site.destination.area (layout c.cpu)) s.mem := by
  intro off align range
  exact ctx.permitted _ (write_slot c site off align range)

theorem ranged_pool {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    ReadWindow (poolArea base) s.mem := by
  intro off align range
  exact ctx.permitted _
    (range_read c.pool.extent c.pool.aligned (fun p h => c.readConstants p (.inr (.inr (.inl h)))) off align range)

theorem add_call_grants {base : Addr} {c : Invocation base} {before s : CPU} (ctx : Context c s)
    (regs : ChildRegisters .norm base c.cpu before s) : Crypto.BlsFpAdd.RISCV64.Standard.EntryGrants s := by
  have params := binary_operands (.inr rfl) regs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a w
    rw [show s.reg 10#5 = _ from params.left]
    exact ranged_slot ctx (.temporary 0) (by decide) i a w
  · intro i a w
    rw [show s.reg 11#5 = _ from params.right]
    exact ranged_slot ctx (.temporary 48) (by decide) i a w
  · intro i a w
    rw [regs.pc]
    exact ctx.permitted _ (range_read c.addPool.extent c.addPool.aligned
      (fun p h => c.readConstants p (.inr (.inr (.inr (.inl h))))) i a w)
  · intro i a w
    rw [show s.reg 12#5 = _ from params.result]
    exact ranged_destination ctx .norm i a w

theorem neg_call_grants {base : Addr} {c : Invocation base} {before s : CPU} (ctx : Context c s)
    (regs : ChildRegisters .imag base c.cpu before s) : Crypto.BlsFpNeg.RISCV64.Standard.Actual.EntryGrants s := by
  have src : s.reg 10 = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have dst : s.reg 11 = ((Slot.output 48).area (layout c.cpu)).base := regs.dest
  refine ⟨?_, ?_, ?_⟩
  · intro i a w
    rw [show s.reg 10#5 = _ from src]
    exact ranged_slot ctx (.temporary 48) (by decide) i a w
  · intro i a w
    rw [regs.pc]
    exact ctx.permitted _ (range_read c.negPool.extent c.negPool.aligned
      (fun p h => c.readConstants p (.inr (.inr (.inr (.inr h))))) i a w)
  · intro i a w
    rw [show s.reg 11#5 = _ from dst]
    exact ranged_destination ctx .imag i a w

end Crypto.BlsFp2Inverse.RISCV64
