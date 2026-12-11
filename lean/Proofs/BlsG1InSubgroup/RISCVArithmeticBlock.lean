import Proofs.BlsG1InSubgroup.RISCVArithmeticPlan

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.Baseline (CallAccess)
open EthLib.Cryptography.Bls (Fp)
open scoped EthLib.Cryptography.Bls.Fp

set_option maxRecDepth 18000

abbrev ScratchValues := Fin 7 → Option Fp

def arithResult (i : Fin 10) (x y : Fp) : Fp := if i.val < 9 then x*y else x+y

def arithWrite (i : Fin 10) (values : ScratchValues) (x y : Fp) : ScratchValues :=
  Function.update values (fieldOutputSlot i) (some (arithResult i x y))

theorem arithmetic_events_public (i : Fin 10) {base : Addr} {s t : CPU}
    (sPC : s.pc = base + (fieldSite i).offset) (tPC : t.pc = base + (fieldSite i).offset)
    (stack : s.reg 2#5 = t.reg 2#5) (point : s.reg 9#5 = t.reg 9#5) :
    arithmeticEvents i s = arithmeticEvents i t := by
  by_cases product : i.val < 9
  · simpa only [arithmeticEvents,if_pos product] using Product.phase_observations_public i sPC tPC stack point
  · simpa only [arithmeticEvents,if_neg product] using Sum.phase_observations_public i sPC tPC stack point

def blockEvents (base : Addr) (s : CPU) (sites : List (Fin 10)) : List (List Access) :=
  sites.flatMap (fun i => arithmeticEvents i {s with pc := base + (fieldSite i).offset})

theorem block_events_public {base : Addr} {s t : CPU} (sites : List (Fin 10))
    (sp : s.reg 2#5 = t.reg 2#5) (point : s.reg 9#5 = t.reg 9#5) :
    blockEvents base s sites = blockEvents base t sites := by
  induction sites with
  | nil => rfl
  | cons i tail ih =>
    rw [show blockEvents base s (i::tail) = _ ++ blockEvents base s tail from rfl,
      show blockEvents base t (i::tail) = _ ++ blockEvents base t tail from rfl, ih]
    exact congrArg (· ++ blockEvents base t tail)
      (arithmetic_events_public i (s := {s with pc := _}) (t := {t with pc := _})
        (base := base) rfl rfl sp point)

inductive ArithmeticBlock (input : Fin 3 → Fp) (beta : Fp) :
    List (Fin 10) → Addr → ScratchValues → Addr → ScratchValues → Prop where
  | nil (off : Addr) (values : ScratchValues) : ArithmeticBlock input beta [] off values off values
  | cons (i : Fin 10) {before after : ScratchValues} {exit : Addr} {sites : List (Fin 10)} (x y : Fp)
      (left : (leftOperand i).value input beta before = some x)
      (right : (rightOperand i).value input beta before = some y)
      (tail : ArithmeticBlock input beta sites (BitVec.ofNat 64 (fieldCallOffset i + 4)) (arithWrite i before x y) exit after) :
      ArithmeticBlock input beta (i :: sites) (fieldSite i).offset before exit after

theorem ArithmeticBlock.retire {base : Addr} {input : Fin 3 → Fp} {beta : Fp}
    {entry exit : Addr} {before after : ScratchValues} {sites : List (Fin 10)}
    (block : ArithmeticBlock input beta sites entry before exit after)
    {original s : CPU} {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {machine : Machine}
    (pc : s.pc = base + entry) (context : FieldContext base original s env machine)
    (values : ArithmeticValues base s input beta before) :
    let events := blockEvents base s sites
    ∃ final out, MixedRun env tick machine s events final out ∧
      FieldContext base original out env final ∧ SystemRegistersAgree machine final ∧
      ArithmeticValues base out input beta after ∧ out.pc = base + exit ∧
      (∀ r ∈ wrapperRetained, out.reg r = s.reg r) ∧
      (∀ p, (scopeAt base original).protected p → ¬(fullStack original).Contains p → out.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a) := by
  induction block generalizing s tick machine with
  | nil => exact ⟨machine,s,.nil _ _ _,context,(fun _ _ => rfl),values,pc,fun _ _ => rfl,
      fun _ _ _ => rfl,by simp [blockEvents]⟩
  | @cons i before after exit sites x y left right tail ih =>
    obtain ⟨mid,ready,first,next,system,step,nextValues,firstAccess⟩ :=
      arithmetic_retire (tick := tick) context pc values left right
    obtain ⟨final,out,last,finished,stable,finalValues,ret,regs,frame,lastAccess⟩ :=
      ih (tick := tick + (arithmeticEvents i s).length) step.returnState.pc next nextValues
    have head : arithmeticEvents i s = arithmeticEvents i {s with pc := base + (fieldSite i).offset} :=
      arithmetic_events_public i pc rfl rfl rfl
    have tailEvents : blockEvents base ready sites = blockEvents base s sites :=
      block_events_public sites (step.returnState.retained 2 (by decide)) (step.returnState.retained 9 (by decide))
    change ∃ final out, MixedRun env tick machine s
      (arithmeticEvents i {s with pc := base + (fieldSite i).offset} ++ blockEvents base s sites) final out ∧ _
    rw [← head, ← tailEvents]
    refine ⟨final,out,first.append last,finished,system.trans stable,
      finalValues,ret,fun r h => (regs r h).trans (step.returnState.retained r h),
      fun p held away => (frame p held away).trans (step.memory p held away),
      ?_⟩
    intro e member a ha
    change e ∈ arithmeticEvents i {s with pc := base + (fieldSite i).offset} ++ blockEvents base s sites at member
    rw [← head, ← tailEvents] at member
    exact (List.mem_append.mp member).elim
      (fun h => firstAccess e h a ha) (fun h => lastAccess e h a ha)

#print axioms ArithmeticBlock.retire

end Crypto.BlsG1InSubgroup.RISCV64
