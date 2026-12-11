import Proofs.BlsG1InSubgroup.RISCVFieldValues

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack)
open EthLib.Cryptography.Bls (Fp)
open scoped EthLib.Cryptography.Bls.Fp

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

attribute [local irreducible] runDecoded observations fieldSite fieldLaunch
  Crypto.Poly1305.RISCV64.execute Crypto.Poly1305.RISCV64.observations

structure FieldStep (base : Addr) (i : Fin 10) (original s out : CPU) (answer : Fp) : Prop where
  returnState : FieldReturn i base s out
  output : FieldValue out ((fieldSite i).output s) answer
  saved : SavedImage original s → SavedImage original out
  localMemory : ∀ p, (scopeAt base original).protected p → ¬(stackRegion s).Contains p →
    ¬(fieldRegion ((fieldSite i).output s)).Contains p → out.mem.cells p = s.mem.cells p
  memory : ∀ p, (scopeAt base original).protected p → ¬(fullStack original).Contains p →
    out.mem.cells p = s.mem.cells p

private theorem saved_held {base : Addr} {original : CPU} (valid : (fullStack original).Valid)
    (p : Addr) (inside : (savedArea original).Contains p) : (scopeAt base original).protected p := by
  apply Or.inr
  apply Or.inl
  rw [saved_slice] at inside
  exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ valid
    (by change 2384 + 112 ≤ 2496; decide) (by decide) p inside

namespace Product

open Crypto.BlsFpMul.RISCV64.StandardCall (stagedCode)

theorem retire_geometry {base : Addr} {i : Fin 10} {original s actual : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {machine : Machine} {x y : Fp}
    (inputs : FieldPhaseInput base i original s actual env machine)
    (caller : FieldCallerMemory base original s)
    (fixed : FixedResources base original s) (site : i.val < 9)
    (left : FieldValue s ((fieldSite i).left base s) x) (right : FieldValue s ((fieldSite i).right base s) y)
    (code : ScheduledCode env Crypto.BlsFpMul.Standard.riscvInstructions (productAnchor base original).pc actual) :
    let child := runDecoded (fieldLaunch i) s
    let shadow := Crypto.Poly1305.RISCV64.execute stagedCode child
    let events := observations (fieldLaunch i) s ++ Crypto.Poly1305.RISCV64.observations stagedCode child
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base original).protected shadow out ∧
      FieldStep base i original s out (x*y) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a) := by
  let child := runDecoded (fieldLaunch i) s
  have entry : FieldEntry i base s child := field_entry i base s inputs.pc
  have a : FieldValue child (child.reg 10#5) x := by
    unfold FieldValue
    rw [entry.memory,show child.reg 10#5 = _ from entry.left]
    exact left
  have b : FieldValue child (child.reg 11#5) y := by
    unfold FieldValue
    rw [entry.memory,show child.reg 11#5 = _ from entry.right]
    exact right
  let call := call_of_geometry entry site caller fixed b.bound
  have align : base.toNat % 2 = 0 := by have := fixed.codeAligned; omega
  have eqCpu : call.cpu = child := rfl
  obtain ⟨final,out,tail,run,view,stable,answer,agreed,trace,access,frame⟩ :=
    retire_phase (tick := tick) inputs align call eqCpu code
  rw [trace,eqCpu] at run access
  have left' : FieldValue call.cpu (call.cpu.reg 10#5) x := eqCpu.symm ▸ a
  have right' : FieldValue call.cpu (call.cpu.reg 11#5) y := eqCpu.symm ▸ b
  have fields := field_of_result left' right' answer
  rw [eqCpu] at fields agreed frame
  have output : FieldValue out ((fieldSite i).output s) (x*y) :=
    (show child.reg 12#5 = _ from entry.output) ▸ fields
  have away := field_phase_avoids_saved entry inputs.stack inputs.stackValid
  have stack := product_stack_inside (entry.stack.trans inputs.stack) inputs.stackValid
  have outputInside := (field_operands_embedded inputs.stack inputs.input entry.toFieldArguments
    inputs.stackValid inputs.pointValid).2.2
  refine ⟨final,out,run,view,stable,agreed,⟨returns inputs.pc eqCpu answer,output,?_,?_,?_⟩,access⟩
  · intro saved
    apply saved.preserved inputs.stackValid
    intro p held
    exact frame p (saved_held inputs.stackValid p held)
      (fun hit => away.1 p ⟨hit,held⟩) (fun hit => away.2 p ⟨hit,held⟩)
  · intro p held awayScratch awayOutput
    have sameStack : stackRegion child = stackRegion s := by
      unfold stackRegion savedStack
      rw [show child.reg 2 = _ from entry.stack]
    have sameOutput : fieldRegion (child.reg 12#5) = fieldRegion ((fieldSite i).output s) :=
      congrArg fieldRegion entry.output
    have away : ¬(fieldRegion (child.reg 12#5)).Contains p := sameOutput.symm ▸ awayOutput
    exact frame p held (sameStack.symm ▸ awayScratch) away
  · intro p held outside
    exact frame p held (fun hit => outside (stack p hit)) (fun hit => outside (outputInside p hit))

#print axioms retire_geometry

end Product

namespace Sum

open Crypto.BlsFpAdd.RISCV64.Standard (fullCode)

theorem retire_geometry {base : Addr} {i : Fin 10} {original s actual : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {machine : Machine} {x y : Fp}
    (inputs : FieldPhaseInput base i original s actual env machine)
    (caller : FieldCallerMemory base original s)
    (fixed : FixedResources base original s) (site : i.val = 9)
    (left : FieldValue s ((fieldSite i).left base s) x) (right : FieldValue s ((fieldSite i).right base s) y)
    (code : ScheduledCode env Crypto.BlsFpAdd.StandardImage.riscvInstructions (sumBase base) actual) :
    let child := runDecoded (fieldLaunch i) s
    let shadow := Crypto.P256.ModAdd.RISCV64.execute fullCode child
    let events := observations (fieldLaunch i) s ++ observations fullCode child
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base original).protected shadow out ∧
      FieldStep base i original s out (x+y) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a) := by
  let child := runDecoded (fieldLaunch i) s
  have entry : FieldEntry i base s child := field_entry i base s inputs.pc
  have a : FieldValue child (child.reg 10#5) x := by
    unfold FieldValue
    rw [entry.memory,show child.reg 10#5 = _ from entry.left]
    exact left
  have b : FieldValue child (child.reg 11#5) y := by
    unfold FieldValue
    rw [entry.memory,show child.reg 11#5 = _ from entry.right]
    exact right
  let call := call_of_geometry entry site caller fixed a.bound b.bound
  have align : base.toNat % 2 = 0 := by have := fixed.codeAligned; omega
  have eqCpu : call.cpu = child := rfl
  obtain ⟨final,out,run,view,stable,answer,agreed,access,frame⟩ :=
    retire_phase (tick := tick) inputs align call eqCpu code
  rw [eqCpu] at run access agreed frame
  have left' : FieldValue call.cpu (call.cpu.reg 10#5) x := eqCpu.symm ▸ a
  have right' : FieldValue call.cpu (call.cpu.reg 11#5) y := eqCpu.symm ▸ b
  have fields := field_of_result left' right' answer
  rw [eqCpu] at fields
  have output : FieldValue out ((fieldSite i).output s) (x+y) :=
    (show child.reg 12#5 = _ from entry.output) ▸ fields
  have away := field_phase_avoids_saved entry inputs.stack inputs.stackValid
  have outputInside := (field_operands_embedded inputs.stack inputs.input entry.toFieldArguments
    inputs.stackValid inputs.pointValid).2.2
  refine ⟨final,out,run,view,stable,agreed,⟨returns inputs.pc eqCpu answer,output,?_,?_,?_⟩,access⟩
  · intro saved
    apply saved.preserved inputs.stackValid
    intro p held
    exact frame p (saved_held inputs.stackValid p held) (fun hit => away.2 p ⟨hit,held⟩)
  · intro p held _ awayOutput
    have sameOutput : fieldRegion (child.reg 12#5) = fieldRegion ((fieldSite i).output s) :=
      congrArg fieldRegion entry.output
    have away : ¬(fieldRegion (child.reg 12#5)).Contains p := sameOutput.symm ▸ awayOutput
    exact frame p held away
  · intro p held outside
    exact frame p held (fun hit => outside (outputInside p hit))

#print axioms retire_geometry

end Sum

end Crypto.BlsG1InSubgroup.RISCV64
