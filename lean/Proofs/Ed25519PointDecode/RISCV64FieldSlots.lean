import Proofs.Ed25519PointDecode.RISCV64FieldDataflow
import Proofs.Ed25519PointDecode.RISCV64RangeFromEntry

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (alignedOffset slice slice_inside slice_valid disjointSlices)

def localField (s : CPU) (offset : Nat) : Region :=
  fieldRegion (s.reg 2#5 + BitVec.ofNat 64 offset)

theorem localField_valid (s : CPU) (frame : (⟨s.reg 2#5, 352⟩ : Region).Valid)
    (offset : Nat) (inside : offset + 32 ≤ 352) : (localField s offset).Valid :=
  slice_valid (off := offset) (count := 32) frame inside (by decide)

theorem localField_inside (s : CPU) (frame : (⟨s.reg 2#5, 352⟩ : Region).Valid)
    (offset : Nat) (inside : offset + 32 ≤ 352) :
    ∀ p, (localField s offset).Contains p → (⟨s.reg 2#5, 352⟩ : Region).Contains p :=
  slice_inside (off := offset) (count := 32) frame inside (by decide)

theorem localField_aligned (s : CPU) (stack : (s.reg 2#5).toNat % 8 = 0)
    (offset : Nat) (aligned : offset % 8 = 0) : (localField s offset).base.toNat % 8 = 0 := by
  apply alignedOffset _ _ stack
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  exact aligned

theorem localField_disjoint (s : CPU) (frame : (⟨s.reg 2#5, 352⟩ : Region).Valid)
    (lhs rhs : Nat) (lf : lhs + 32 ≤ 352) (rf : rhs + 32 ≤ 352)
    (lm : lhs % 32 = 0) (rm : rhs % 32 = 0) (distinct : lhs ≠ rhs) :
    (localField s lhs).Disjoint (localField s rhs) := by
  by_cases order : lhs < rhs
  · exact disjointSlices (lo := lhs) (hi := rhs) (lowCount := 32) (highCount := 32)
      frame lf rf (by decide) (by decide) (by omega)
  · intro p both
    exact disjointSlices (lo := rhs) (hi := lhs) (lowCount := 32) (highCount := 32)
      frame rf lf (by decide) (by decide) (by omega) p ⟨both.2, both.1⟩

def ValidFieldArgument : Argument → Prop
  | .stack offset => offset % 32 = 0 ∧ offset + 32 ≤ 352
  | .literal offset => (offset = coefficientOffset ∨ offset = exponentOffset ∨ offset = sqrtMinusOneOffset) ∧ offset % 8 = 0
  | .regOffset r offset => (r = 18#5 ∧ offset = 0) ∨ (r = 8#5 ∧ offset = 96)

instance (a : Argument) : Decidable (ValidFieldArgument a) := by
  cases a <;> unfold ValidFieldArgument <;> infer_instance

set_option maxRecDepth 16000 in
theorem stage_slots :
    ∀ i : Fin candidateStages.size, let stage := stageAt i
      ValidFieldArgument (stage.arg 10) ∧ ValidFieldArgument (stage.writeSlot) ∧
      stage.arg 10 ≠ stage.writeSlot ∧
      (stage.call ≠ .freeze → ValidFieldArgument (stage.arg 11) ∧ stage.arg 11 ≠ stage.writeSlot) := by
  decide +kernel

theorem stage_binding (base : Addr) (s : CPU) (i : Fin candidateStages.size)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) (reg : Reg)
    (supplied : ∃ arg, (reg, arg) ∈ (stageAt i).args) :
    (execute (stageCode i) s).reg reg = ((stageAt i).arg reg).address base s := by
  have same := (stage_argument_effect base i s pc).arguments
  generalize (stageAt i) = stage at same supplied ⊢
  let entered := execute (stageCode i) s
  change stage.args.map (fun arg => entered.reg arg.1) =
    stage.args.map (fun arg => arg.2.address base s) at same
  unfold FieldStage.arg
  generalize stage.args = args at same supplied ⊢
  induction args with
  | nil => obtain ⟨_, impossible⟩ := supplied; exact False.elim (List.not_mem_nil impossible)
  | cons hd tl ih =>
    obtain ⟨r, value⟩ := hd
    simp only [List.map_cons, List.cons.injEq] at same
    by_cases found : r = reg
    · subst r
      simpa using same.1
    · have test : (r == reg) = false := Bool.eq_false_of_not_eq_true (fun h => found (beq_iff_eq.mp h))
      simp only [List.find?_cons, test, Bool.false_eq_true]
      apply ih same.2
      obtain ⟨arg, member⟩ := supplied
      rcases List.mem_cons.mp member with impossible | rest
      · exact False.elim (found (congrArg Prod.fst impossible).symm)
      · exact ⟨arg, rest⟩

set_option maxRecDepth 16000 in
theorem stage_has_arguments :
    ∀ i : Fin candidateStages.size, let stage := stageAt i
      ((stage.args.any fun arg => arg.1 == 10#5) = true) ∧
      ((stage.args.any fun arg => arg.1 == 11#5) = true) ∧
      (stage.call ≠ .freeze → (stage.args.any fun arg => arg.1 == 12#5) = true) := by
  decide +kernel

theorem stage_input_binding (base : Addr) (s : CPU) (i : Fin candidateStages.size)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    (execute (stageCode i) s).reg 10#5 = ((stageAt i).arg 10#5).address base s ∧
    (execute (stageCode i) s).reg 11#5 = ((stageAt i).arg 11#5).address base s ∧
    ((stageAt i).call ≠ .freeze →
      (execute (stageCode i) s).reg 12#5 = ((stageAt i).arg 12#5).address base s) := by
  have existsBinding (reg : Reg) (seen : ((stageAt i).args.any fun arg => arg.1 == reg) = true) :
      ∃ arg, (reg, arg) ∈ (stageAt i).args := by
    obtain ⟨⟨r, arg⟩, atStage, found⟩ := List.any_eq_true.mp seen
    have same : r = reg := beq_iff_eq.mp found
    exact ⟨arg, same ▸ atStage⟩
  exact ⟨stage_binding base s i pc _ (existsBinding _ (stage_has_arguments i).1),
    stage_binding base s i pc _ (existsBinding _ (stage_has_arguments i).2.1),
    fun h => stage_binding base s i pc _ (existsBinding _ ((stage_has_arguments i).2.2 h))⟩

def LocalSlot : Argument → Prop
  | .stack offset => offset % 32 = 0 ∧ offset + 32 ≤ 352
  | _ => False

instance (a : Argument) : Decidable (LocalSlot a) := by
  cases a <;> unfold LocalSlot <;> infer_instance

def SourceSlot : Argument → Prop
  | .regOffset .. => False
  | .stack offset => LocalSlot (.stack offset)
  | .literal offset => ValidFieldArgument (.literal offset)

instance (a : Argument) : Decidable (SourceSlot a) := by
  cases a <;> unfold SourceSlot <;> infer_instance

set_option maxRecDepth 16000 in
theorem prefix_slots :
    ∀ i : Fin candidateStages.size, i.val < 18 → let stage := stageAt i
      LocalSlot (stage.writeSlot) ∧ SourceSlot (stage.arg 10) ∧
      (stage.call ≠ .freeze → SourceSlot (stage.arg 11)) := by
  decide +kernel

def LocalStage (i : Fin candidateStages.size) : Prop :=
  i.val < 19 ∨ i.val = 20 ∨ i.val = 21

instance (i : Fin candidateStages.size) : Decidable (LocalStage i) := by
  unfold LocalStage
  infer_instance

set_option maxRecDepth 16000 in
theorem local_stage_slots :
    ∀ i : Fin candidateStages.size, LocalStage i → let stage := stageAt i
      LocalSlot (stage.writeSlot) ∧ SourceSlot (stage.arg 10) ∧
      (stage.call ≠ .freeze → SourceSlot (stage.arg 11)) := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem power_is_prefix :
    ∀ i : Fin candidateStages.size, (stageAt i).call = .pow → i.val < 18 := by
  decide +kernel

structure PrefixFieldPlacement (base : Addr) (s : CPU) : Prop where
  stack : (⟨s.reg 2#5, 352⟩ : Region).Valid
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackReadable : ∀ p, (⟨s.reg 2#5, 352⟩ : Region).Contains p → s.mem.canRead p 1 = true
  stackWritable : ∀ p, (⟨s.reg 2#5, 352⟩ : Region).Contains p → s.mem.canWrite p 1 = true
  baseAligned : base.toNat % 8 = 0
  literalFits : ∀ off, SourceSlot (.literal off) → (fieldRegion (base + BitVec.ofNat 64 off)).Valid
  literalReadable : ∀ off, SourceSlot (.literal off) → ∀ p,
    (fieldRegion (base + BitVec.ofNat 64 off)).Contains p → s.mem.canRead p 1 = true
  stackLiteral : ∀ off, SourceSlot (.literal off) →
    (⟨s.reg 2#5, 352⟩ : Region).Disjoint (fieldRegion (base + BitVec.ofNat 64 off))

theorem PrefixFieldPlacement.localSlots {base : Addr} {s : CPU}
    (placement : PrefixFieldPlacement base s) {arg : Argument} (valid : LocalSlot arg) :
    let region := fieldRegion (arg.address base s)
    region.Valid ∧ region.base.toNat % 8 = 0 ∧
    ∀ p, region.Contains p →
      (⟨s.reg 2#5, 352⟩ : Region).Contains p ∧ s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true := by
  cases arg with
  | stack offset =>
    obtain ⟨align, fit⟩ := valid
    have stackAlign : (s.reg 2#5).toNat % 8 = 0 := by have h := placement.stackAligned; omega
    refine ⟨localField_valid s placement.stack offset fit,
      localField_aligned s stackAlign offset (by omega), ?_⟩
    intro p member
    have inside := localField_inside s placement.stack offset fit p member
    exact ⟨inside, placement.stackReadable p inside, placement.stackWritable p inside⟩
  | literal | regOffset => exact False.elim valid

theorem PrefixFieldPlacement.sourceSlots {base : Addr} {s : CPU}
    (placement : PrefixFieldPlacement base s) {arg : Argument} (valid : SourceSlot arg) :
    let region := fieldRegion (arg.address base s)
    region.Valid ∧ region.base.toNat % 8 = 0 ∧ ∀ p, region.Contains p → s.mem.canRead p 1 = true := by
  cases arg with
  | stack offset =>
    obtain ⟨fit, align, contents⟩ := placement.localSlots (arg := .stack offset) valid
    exact ⟨fit, align, fun p hit => (contents p hit).2.1⟩
  | literal offset =>
    have align := valid.2
    refine ⟨placement.literalFits _ valid, alignedOffset _ _ placement.baseAligned ?_, placement.literalReadable _ valid⟩
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    exact align
  | regOffset => exact False.elim valid

theorem PrefixFieldPlacement.separateSlots {base : Addr} {s : CPU}
    (placement : PrefixFieldPlacement base s) {dst src : Argument}
    (out : LocalSlot dst) (source : SourceSlot src) (distinct : dst ≠ src) :
    (fieldRegion (dst.address base s)).Disjoint (fieldRegion (src.address base s)) := by
  cases dst with
  | literal | regOffset => exact False.elim out
  | stack d =>
    cases src with
    | stack r =>
      exact localField_disjoint s placement.stack d r out.2 source.2 out.1 source.1
        (fun same => distinct (congrArg Argument.stack same))
    | literal r =>
      intro p hit
      have inside := localField_inside s placement.stack d out.2 p hit.1
      exact placement.stackLiteral r source p ⟨inside, hit.2⟩
    | regOffset => exact False.elim source

end Crypto.Ed25519.PointDecode.RISCV64
