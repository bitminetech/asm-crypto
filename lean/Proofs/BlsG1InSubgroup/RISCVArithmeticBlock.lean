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

inductive ArithmeticBlock (input : Fin 3 → Fp) (beta : Fp) :
    Addr → ScratchValues → Addr → ScratchValues → Prop where
  | nil (off : Addr) (values : ScratchValues) : ArithmeticBlock input beta off values off values
  | cons (i : Fin 10) {before after : ScratchValues} {exit : Addr} (x y : Fp)
      (left : (leftOperand i).value input beta before = some x)
      (right : (rightOperand i).value input beta before = some y)
      (tail : ArithmeticBlock input beta (BitVec.ofNat 64 (fieldCallOffset i + 4)) (arithWrite i before x y) exit after) :
      ArithmeticBlock input beta (fieldSite i).offset before exit after

theorem ArithmeticBlock.retire {base : Addr} {input : Fin 3 → Fp} {beta : Fp}
    {entry exit : Addr} {before after : ScratchValues}
    (block : ArithmeticBlock input beta entry before exit after)
    {original s : CPU} {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {machine : Machine}
    (pc : s.pc = base + entry) (context : FieldContext base original s env machine)
    (values : ArithmeticValues base s input beta before) :
    ∃ events final out, MixedRun env tick machine s events final out ∧
      FieldContext base original out env final ∧ SystemRegistersAgree machine final ∧
      ArithmeticValues base out input beta after ∧ out.pc = base + exit ∧
      (∀ r ∈ wrapperRetained, out.reg r = s.reg r) ∧
      (∀ p, (scopeAt base original).protected p → ¬(fullStack original).Contains p → out.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a) := by
  induction block generalizing s tick machine with
  | nil => exact ⟨[],machine,s,.nil _ _ _,context,(fun _ _ => rfl),values,pc,fun _ _ => rfl,
      fun _ _ _ => rfl,by simp⟩
  | @cons i before after exit x y left right tail ih =>
    obtain ⟨mid,ready,first,next,system,step,nextValues,firstAccess⟩ :=
      arithmetic_retire (tick := tick) context pc values left right
    obtain ⟨events,final,out,last,finished,stable,finalValues,ret,regs,frame,lastAccess⟩ :=
      ih (tick := tick + (arithmeticEvents i s).length) step.returnState.pc next nextValues
    exact ⟨arithmeticEvents i s ++ events,final,out,first.append last,finished,system.trans stable,
      finalValues,ret,fun r h => (regs r h).trans (step.returnState.retained r h),
      fun p held away => (frame p held away).trans (step.memory p held away),
      fun e member a ha => (List.mem_append.mp member).elim
        (fun h => firstAccess e h a ha) (fun h => lastAccess e h a ha)⟩

#print axioms ArithmeticBlock.retire

end Crypto.BlsG1InSubgroup.RISCV64
