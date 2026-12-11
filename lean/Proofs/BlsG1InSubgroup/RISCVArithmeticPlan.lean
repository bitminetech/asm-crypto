import Proofs.BlsG1InSubgroup.RISCVWorkValues

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule Access memoryEvent)
open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open EthLib.Cryptography.Bls (Fp)
open scoped EthLib.Cryptography.Bls.Fp

set_option maxRecDepth 20000

inductive Operand
  | work (slot : Fin 7)
  | input (slot : Fin 3)
  | beta

def leftOperand (i : Fin 10) : Operand :=
  [.work 2, .input 2, .input 0, .work 5, .work 0, .work 3, .work 4, .input 1, .work 1, .work 4][i.val]'i.isLt

def rightOperand (i : Fin 10) : Operand :=
  [.work 2, .input 2, .beta, .work 3, .work 4, .work 2, .input 2, .work 5, .work 3, .work 5][i.val]'i.isLt

def Operand.address (base : Addr) (s : CPU) : Operand → Addr
  | .work j => workAddr s j
  | .input j => inputAddr s j
  | .beta => betaAddr base

def Operand.value (input : Fin 3 → Fp) (beta : Fp) (scratch : Fin 7 → Option Fp) : Operand → Option Fp
  | .work j => scratch j
  | .input j => some (input j)
  | .beta => some beta

theorem left_address (i : Fin 10) (base : Addr) (s : CPU) :
    (fieldSite i).left base s = (leftOperand i).address base s := by fin_cases i <;> rfl

theorem right_address (i : Fin 10) (base : Addr) (s : CPU) :
    (fieldSite i).right base s = (rightOperand i).address base s := by fin_cases i <;> rfl

structure ArithmeticValues (base : Addr) (s : CPU) (input : Fin 3 → Fp) (beta : Fp)
    (scratch : Fin 7 → Option Fp) : Prop where
  point : ∀ j, FieldValue s (inputAddr s j) (input j)
  constant : FieldValue s (betaAddr base) beta
  work : WorkValues s scratch

theorem ArithmeticValues.operand {base : Addr} {s : CPU} {input : Fin 3 → Fp} {beta x : Fp}
    {scratch : Fin 7 → Option Fp} (values : ArithmeticValues base s input beta scratch)
    (source : Operand) (chosen : source.value input beta scratch = some x) :
    FieldValue s (source.address base s) x := by
  cases source with
  | work j => exact values.work j x chosen
  | input j => exact (Option.some.inj chosen) ▸ values.point j
  | beta => exact (Option.some.inj chosen) ▸ values.constant

theorem ArithmeticValues.after_step {base : Addr} {i : Fin 10} {original s out : CPU}
    {input : Fin 3 → Fp} {beta result : Fp} {scratch : Fin 7 → Option Fp}
    (values : ArithmeticValues base s input beta scratch) (memory : FieldCallerMemory base original s)
    (step : FieldStep base i original s out result) :
    ArithmeticValues base out input beta (Function.update scratch (fieldOutputSlot i) (some result)) :=
  ⟨fun j => step.keep_input memory (values.point j),step.keep_beta memory values.constant,step.update memory values.work⟩

theorem ArithmeticValues.mark {base : Addr} {original s t : CPU}
    {input : Fin 3 → Fp} {beta : Fp} {scratch : Fin 7 → Option Fp}
    (values : ArithmeticValues base s input beta scratch) (memory : FieldCallerMemory base original s)
    (stack : t.reg 2#5 = s.reg 2#5) (point : t.reg 9#5 = s.reg 9#5)
    (same : ∀ p, (scopeAt base original).protected p → t.mem.cells p = s.mem.cells p) :
    ArithmeticValues base t input beta scratch := by
  have preserve {addr : Addr} {v : Fp} (value : FieldValue s addr v)
      (valid : (fieldRegion addr).Valid)
      (held : ∀ a, (fieldRegion addr).Contains a → (scopeAt base original).protected a) :
      FieldValue t addr v := by
    apply value.preserved
    intro j hj
    exact same _ (held _ (caller_region_contains_offset (fieldRegion addr) valid j hj))
  constructor
  · intro j
    have address : inputAddr t j = inputAddr s j := by simp only [inputAddr,point]
    rw [address]
    apply preserve (values.point j)
    · rw [inputAddr,point_field_slice memory.originalPointPointer]
      apply slice_valid _ _ _ memory.pointValid _ (by decide)
      change 48 * j.val + 48 ≤ 144
      have := j.isLt
      omega
    · intro a ha
      rw [inputAddr,point_field_slice memory.originalPointPointer] at ha
      apply Or.inl
      refine .inr (.inr (.inr (.inl (slice_inside _ _ _ memory.pointValid ?_ (by decide) _ ha))))
      change 48 * j.val + 48 ≤ 144
      have := j.isLt
      omega
  · exact preserve values.constant memory.betaValid (fun a ha => .inl (.inr (.inr (.inl ha))))
  · intro j v hv
    have address : workAddr t j = workAddr s j := by simp only [workAddr,stack]
    rw [address]
    have bounded : 2048 + 48 * j.val + 48 ≤ (fullStack original).bytes := by
      change 2048 + 48 * j.val + 48 ≤ 2496
      have := j.isLt
      omega
    apply preserve (values.work j v hv)
    · rw [work_slot_extent j memory.stackPosition]
      exact slice_valid _ _ _ memory.stackValid bounded (by decide)
    · intro a ha
      rw [work_slot_extent j memory.stackPosition] at ha
      exact .inr (.inl (slice_inside _ _ _ memory.stackValid bounded (by decide) _ ha))

def arithmeticEvents (i : Fin 10) (s : CPU) : List (List Access) :=
  observations (fieldLaunch i) s ++
    if i.val < 9 then Crypto.Poly1305.RISCV64.observations Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode
      (runDecoded (fieldLaunch i) s)
    else observations Crypto.BlsFpAdd.RISCV64.Standard.fullCode (runDecoded (fieldLaunch i) s)

theorem arithmetic_retire {base : Addr} {i : Fin 10} {original s : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {machine : Machine}
    {input : Fin 3 → Fp} {beta x y : Fp} {scratch : Fin 7 → Option Fp}
    (context : FieldContext base original s env machine)
    (pc : s.pc = base + (fieldSite i).offset)
    (values : ArithmeticValues base s input beta scratch)
    (left : (leftOperand i).value input beta scratch = some x)
    (right : (rightOperand i).value input beta scratch = some y) :
    let result := if i.val < 9 then x*y else x+y
    let updated := Function.update scratch (fieldOutputSlot i) (some result)
    ∃ final out, MixedRun env tick machine s (arithmeticEvents i s) final out ∧
      FieldContext base original out env final ∧ SystemRegistersAgree machine final ∧
      FieldStep base i original s out result ∧ ArithmeticValues base out input beta updated ∧
      ∀ e ∈ arithmeticEvents i s, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a) := by
  have l : FieldValue s ((fieldSite i).left base s) x := by
    rw [left_address]
    exact values.operand _ left
  have r : FieldValue s ((fieldSite i).right base s) y := by
    rw [right_address]
    exact values.operand _ right
  dsimp only
  by_cases product : i.val < 9
  · simp only [arithmeticEvents,if_pos product]
    obtain ⟨final,out,run,next,system,step,owned⟩ :=
      Product.retire_context (tick := tick) context pc product l r
    exact ⟨final,out,run,next,system,step,values.after_step context.memory step,owned⟩
  · simp only [arithmeticEvents,if_neg product]
    have sum : i.val = 9 := by have := i.isLt; omega
    obtain ⟨final,out,run,next,system,step,owned⟩ :=
      Sum.retire_context (tick := tick) context pc sum l r
    exact ⟨final,out,run,next,system,step,values.after_step context.memory step,owned⟩

#print axioms arithmetic_retire

end Crypto.BlsG1InSubgroup.RISCV64
