import Proofs.BlsG2Decode.ARMSubgroupLayout
import Proofs.BlsG2Decode.Canonical
import Proofs.BlsG2Decode.ARMOutput

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsG2InSubgroup.ARM64 (Resources slot flagRegion scopeAt imageRegion constants LinkedTables)
open Crypto.BlsG2Uncompress.ARM64 (inputBytes)

structure SubgroupStatic (base : Address) (s : State) : Prop where
  baseAligned : (subgroupBase base).toNat % 8 = 0
  linkAligned : (base + 64#64).toNat % 4 = 0
  loaded : ∀ i, (imageAt base (.subgroup i)).CodeLoaded s.mem
  codeValid : ∀ i, (imageRegion (subgroupBase base) i).Valid
  stackCode : ∀ i, (stack s).Disjoint (imageRegion (subgroupBase base) i)
  stackPools : ∀ p, (stack s).Contains p → ¬ constants (subgroupBase base) p
  tables : LinkedTables (subgroupBase base) s.mem
  pools : ∀ p, constants (subgroupBase base) p → s.mem.canRead p 1 = true

structure AtPredicate (base : Address) (s t : State) (events : List InstructionObservation)
    (parsedPoint : BlsG2Neg.Point) : Prop extends Placed s t where
  path : LinkedExecution (imageAt base) s events t
  pc : t.pc = subgroupBase base
  live : t.status = .Running
  link : t.readReg64 .lr = base + 64#64
  accepted : BlsG2Uncompress.reference (inputBytes s) = some parsedPoint
  written : BlsG2Double.readPoint t.mem (t.readReg64 .x0) = parsedPoint
  outside : ∀ p, ¬ (ARM64.stack s).Contains p → t.mem.cells p = s.mem.cells p

variable {base : Address} {s t : State} {events : List InstructionObservation} {point : BlsG2Neg.Point}

def admit_subgroup (h : AtPredicate base s t events point) (res : SubgroupStatic base s)
    (space : 3888 ≤ s.sp.toNat) (aligned : s.spAligned = true)
    (read : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true) :
    Resources (subgroupBase base) := by
  have valid := stack_valid space
  have align : s.sp.toNat % 8 = 0 := by
    have a := congrArg BitVec.toNat (beq_iff_eq.mp aligned)
    change (s.sp.toNat &&& (2^4 - 1)) = 0 at a
    rw [Nat.and_two_pow_sub_one_eq_mod] at a
    omega
  have child := subgroup_stack h.toPlaced
  have pointAt := subgroup_point h.toPlaced
  have flag := subgroup_flag h.toPlaced
  have split := subgroup_disjoint h.toPlaced valid
  have stackFlag := split.1
  have stackPoint := split.2.1
  have pointFlag := split.2.2
  have inside p (held : (predicateStack t).Contains p) : (stack s).Contains p :=
    Core.arm.inside _ valid .predicate p (child ▸ held)
  have exclusive p (held : (scopeAt (subgroupBase base) t).exclusive p) : (stack s).Contains p :=
    held.elim (inside p) fun f => Core.arm.inside _ valid .flag p (show (flagSlot s).Contains p from flag ▸ f)
  refine {
    cpu := t, pc := h.pc, live := h.live, aligned := ?_, alignedBase := res.baseAligned
    alignedReturn := by rw [h.link]; exact res.linkAligned
    layout := subgroup_layout h.toPlaced align space
    available := ?_, flagValid := ?_, flagAligned := ?_, flagApart := stackFlag
    inStack := subgroup_inside h.toPlaced valid
    childApart := subgroup_child_apart h.toPlaced valid
    savedApart := subgroup_saved_apart h.toPlaced valid
    code := fun i => h.path.keeps_code (res.loaded i)
    codeValid := res.codeValid, separate := ?_, tables := ?_, reads := ?_
    pools := fun p member => keeps_read h.path _ _ (res.pools p member)
    readStack := fun p member => keeps_read h.path _ _ (read p (inside p member))
    writes := fun p member => keeps_write h.path _ _ (write p (exclusive p member))
    canonical := parser_canonical h.accepted h.written
  }
  · change ((t.sp &&& 15#64) == 0#64) = true
    rw [h.stack, BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp aligned) (by decide)]
    rfl
  · rw [h.stack, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    change 3488 ≤ s.sp.toNat - 400
    omega
  · rw [flag]
    exact Core.arm.slot_valid s.sp valid .flag
  · change (flagRegion t).base.toNat % 8 = 0
    rw [flag]
    exact Geometry.aligned .arm s.sp align space 3776 (by decide) (by decide)
  · intro p ex shared
    rcases shared with ⟨i, code⟩ | table | src
    · exact res.stackCode i p ⟨exclusive p ex, code⟩
    · exact res.stackPools p (exclusive p ex) table
    · exact ex.elim (fun a => stackPoint p ⟨a, src⟩) (fun b => pointFlag p ⟨src, b⟩)
  · exact res.tables.change (fun p member => read8_of_cell p
      (h.outside p (fun onStack => res.stackPools p onStack member)))
  · intro i p held
    apply keeps_read h.path
    apply read
    by_cases original : i = .input
    · subst i
      exact Core.arm.inside _ valid .point p (show (pointSlot s).Contains p from pointAt ▸ held)
    · exact inside p (subgroup_inside h.toPlaced valid i original p held)

theorem admitted_cpu (h : AtPredicate base s t events point) (res : SubgroupStatic base s)
    (space : 3888 ≤ s.sp.toNat) (aligned : s.spAligned = true)
    (read : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true) :
    (admit_subgroup h res space aligned read write).cpu = t := rfl

#print axioms admitted_cpu

end Crypto.BlsG2Decode.ARM64
