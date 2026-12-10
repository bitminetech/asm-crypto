import Proofs.BlsG1InSubgroup.RISCVStack
import Proofs.BlsG1InSubgroup.RISCVFieldRetirement

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope Region)
open Crypto.BlsG1InSubgroup.Image
open Crypto.BlsG1Double (pointRegion)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_inside)
open Crypto.BlsG1Mul.Standard.RISCV64 (entryStack entryLiteral doubleAnchor addAnchor prepared codeBytes)

set_option maxRecDepth 18000

def originalPoint (s : CPU) : Region := pointRegion (s.reg 10#5)

def resultRegion (s : CPU) : Region := ⟨s.reg 11#5,8⟩

def scalarAnchor (base : Addr) (s : CPU) : CPU := {s with pc := base + BitVec.ofInt 64 riscvMulPointDelta}

def productAnchor (base : Addr) (s : CPU) : CPU := {s with pc := base + BitVec.ofInt 64 riscvMulFieldDelta}

def sumBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvAddFieldDelta

def wrapperRegion (base : Addr) : Region := ⟨base,byteLength riscvInstructions + 2⟩

def scalarLiteral (base : Addr) : Region := ⟨base + BitVec.ofInt 64 riscvScalarDelta,32⟩

def betaLiteral (base : Addr) : Region := ⟨base + BitVec.ofInt 64 riscvBetaDelta,48⟩

def scalarFixed (s : CPU) (p : Addr) : Prop :=
  codeBytes s p ∨ (entryLiteral s).Contains p ∨
    (∃ op, (Crypto.BlsG1Double.Standard.RISCV64.poolRegion (doubleAnchor s (prepared s)) op).Contains p) ∨
    (∃ op, (Crypto.BlsG1Add.Standard.RISCV64.poolRegion (addAnchor s (prepared s)) op).Contains p) ∨
    (Crypto.BlsG1Add.Standard.RISCV64.oneRegion (addAnchor s (prepared s))).Contains p

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := scalarFixed (scalarAnchor base s) p ∨
    (scalarLiteral base).Contains p ∨ (betaLiteral base).Contains p ∨ (originalPoint s).Contains p ∨
    (wrapperRegion base).Contains p ∨
    (Crypto.BlsFpMul.RISCV64.StandardCall.codeRegion (productAnchor base s).pc).Contains p ∨
    (Crypto.BlsFpMul.RISCV64.StandardCall.constantRegion (productAnchor base s)).Contains p ∨
    (Crypto.BlsFpAdd.RISCV64.Standard.codeRegion (sumBase base)).Contains p ∨
    (Crypto.BlsFpAdd.RISCV64.Standard.modulusRegion (sumBase base)).Contains p
  exclusive p := (fullStack s).Contains p ∨ (resultRegion s).Contains p

theorem scalar_fixed_pc (s t : CPU) (pc : s.pc = t.pc) (p : Addr) :
    scalarFixed s p ↔ scalarFixed t p := by
  have code : codeBytes s p ↔ codeBytes t p := by
    unfold codeBytes
    rw [Crypto.BlsG1Mul.Standard.RISCV64.images_public s t pc]
  unfold scalarFixed entryLiteral
  simp only [code, pc, doubleAnchor, addAnchor]
  rfl

theorem scalar_scope_embedded {base : Addr} {original s call : CPU} {again : Bool}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (point : s.reg 9#5 = original.reg 10#5)
    (entry : ScalarEntry again base s call)
    (valid : (fullStack original).Valid) :
    (∀ p, (Crypto.BlsG1Mul.Standard.RISCV64.scopeAt call).protected p → (scopeAt base original).protected p) ∧
    (∀ p, (Crypto.BlsG1Mul.Standard.RISCV64.scopeAt call).exclusive p → (scopeAt base original).exclusive p) := by
  have stack := scalar_stack (entry.stack.trans position)
  have output := scalar_output position entry
  have addr : call.pc = (scalarAnchor base original).pc := entry.pc
  have pointHeld (p : Addr) (h : (pointRegion (call.reg 10#5)).Contains p) : (scopeAt base original).protected p := by
    cases again
    · have source : call.reg 10#5 = s.reg 9#5 := entry.point
      rw [source,point] at h
      exact .inl (.inr (.inr (.inr (.inl h))))
    · have source : call.reg 10#5 = s.reg 2#5 + 144#64 := entry.point
      have slot : pointRegion (call.reg 10#5) = Crypto.BlsFp12Conjugate.slice (fullStack original) 2192 144 := by
        unfold pointRegion Crypto.BlsFp12Conjugate.slice fullStack
        rw [source,position]
        congr 1
        bv_omega
      rw [slot] at h
      exact .inr (.inl (slice_inside _ _ _ valid (by simp [fullStack]) (by decide) p h))
  have exclusive (p : Addr) (h : (Crypto.BlsG1Mul.Standard.RISCV64.scopeAt call).exclusive p) :
      (scopeAt base original).exclusive p := by
    apply Or.inl
    rcases h with dst | stk
    · rw [output] at dst
      exact slice_inside _ _ _ valid (by cases again <;> simp [scalarOutputOffset,fullStack]) (by decide) p dst
    · rw [stack] at stk
      exact slice_inside _ _ _ valid (by simp [fullStack]) (by decide) p stk
  refine ⟨?_,exclusive⟩
  intro p member
  have fixed (h : scalarFixed call p) : (scopeAt base original).protected p :=
    .inl (.inl ((scalar_fixed_pc call (scalarAnchor base original) addr p).mp h))
  rcases member with shared | owned
  · rcases shared with code | infinity | input | literal | doublePool | addPool | one
    · exact fixed (.inl code)
    · exact fixed (.inr (.inl infinity))
    · exact pointHeld _ input
    · have address : call.reg 11#5 = _ := entry.scalar
      rw [address] at literal
      exact .inl (.inr (.inl literal))
    · exact fixed (.inr (.inr (.inl doublePool)))
    · exact fixed (.inr (.inr (.inr (.inl addPool))))
    · exact fixed (.inr (.inr (.inr (.inr one))))
  · exact .inr (exclusive _ owned)

private theorem field_stack_inside {original s : CPU} {address : Addr}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (valid : (fullStack original).Valid) (owned : fieldStackAddress s address)
    (p : Addr) (hit : (⟨address,48⟩ : Region).Contains p) :
    (fullStack original).Contains p := by
  obtain ⟨offset,fit,_,rfl⟩ := owned
  have slot : (⟨s.reg 2#5 + BitVec.ofNat 64 offset,48⟩ : Region) =
      slice (fullStack original) (2048 + offset) 48 := by
    unfold slice fullStack
    rw [position,BitVec.ofNat_add]
    congr 1
    bv_omega
  rw [slot] at hit
  exact slice_inside _ _ _ valid (by change 2048 + offset + 48 ≤ 2496; omega) (by decide) p hit

private theorem field_point_inside {original s : CPU} {address : Addr}
    (point : s.reg 9#5 = original.reg 10#5)
    (valid : (originalPoint original).Valid) (input : fieldPointAddress s address)
    (p : Addr) (hit : (⟨address,48⟩ : Region).Contains p) :
    (originalPoint original).Contains p := by
  obtain ⟨offset,fit,_,rfl⟩ := input
  have slot : (⟨s.reg 9#5 + BitVec.ofNat 64 offset,48⟩ : Region) =
      slice (originalPoint original) offset 48 := by unfold slice originalPoint pointRegion; rw [point]
  rw [slot] at hit
  exact slice_inside _ _ _ valid (by exact fit) (by decide) p hit

theorem field_operands_embedded {base : Addr} {original s call : CPU} {i : Fin 10}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (point : s.reg 9#5 = original.reg 10#5)
    (entry : FieldArguments i base s call)
    (stackValid : (fullStack original).Valid) (pointValid : (originalPoint original).Valid) :
    (∀ p, (⟨call.reg 10#5,48⟩ : Region).Contains p → (scopeAt base original).protected p) ∧
    (∀ p, (⟨call.reg 11#5,48⟩ : Region).Contains p → (scopeAt base original).protected p) ∧
    (∀ p, (⟨call.reg 12#5,48⟩ : Region).Contains p → (fullStack original).Contains p) := by
  obtain ⟨left,right,output⟩ := field_address_cases i base s
  have inputs {address : Addr} (location : fieldStackAddress s address ∨ fieldPointAddress s address)
      (p : Addr) (hit : (⟨address,48⟩ : Region).Contains p) : (scopeAt base original).protected p := by
    rcases location with stack | originalInput
    · exact .inr (.inl (field_stack_inside position stackValid stack p hit))
    · exact .inl (.inr (.inr (.inr (.inl (field_point_inside point pointValid originalInput p hit)))))
  have l : call.reg 10#5 = _ := entry.left
  have r : call.reg 11#5 = _ := entry.right
  have out : call.reg 12#5 = _ := entry.output
  refine ⟨?_,?_,?_⟩
  · rw [l]; exact inputs left
  · rw [r]
    rcases right with a | b | beta
    · exact inputs (.inl a)
    · exact inputs (.inr b)
    · rw [beta]
      exact fun p hit => .inl (.inr (.inr (.inl hit)))
  · rw [out]; exact field_stack_inside position stackValid output

open Crypto.BlsFpMul.RISCV64.StandardCall (scope codeRegion constantRegion poolAddress)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack)

theorem product_stack_inside {original s : CPU}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (valid : (fullStack original).Valid) :
    ∀ p, (stackRegion s).Contains p → (fullStack original).Contains p := by
  have slot : stackRegion s = slice (fullStack original) 1968 80 := by
    unfold stackRegion savedStack fullStack slice
    rw [show s.reg 2 = _ from position]
    congr 1
    bv_omega
  rw [slot]
  exact slice_inside _ _ _ valid (by simp [fullStack]) (by decide)

theorem product_scope_embedded {base : Addr} {original s call : CPU} {i : Fin 10}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (point : s.reg 9#5 = original.reg 10#5)
    (entry : FieldArguments i base s call)
    (target : call.pc = (productAnchor base original).pc)
    (stackValid : (fullStack original).Valid) (pointValid : (originalPoint original).Valid) :
    (∀ p, (scope call.pc call).protected p → (scopeAt base original).protected p) ∧
    (∀ p, (scope call.pc call).exclusive p → (scopeAt base original).exclusive p) := by
  obtain ⟨left,right,output⟩ := field_operands_embedded position point entry stackValid pointValid
  have stack : call.reg 2#5 = original.reg 2#5 - 448#64 := entry.stack.trans position
  have exclusive (p : Addr) (hit : (scope call.pc call).exclusive p) : (scopeAt base original).exclusive p := by
    apply Or.inl
    rcases hit with dst | stk
    · exact output _ dst
    · exact product_stack_inside stack stackValid _ stk
  refine ⟨?_,exclusive⟩
  intro p hit
  rcases hit with shared | owned
  · rcases shared with code | constants | operands
    · have h : (codeRegion call.pc).Contains p := code
      rw [target] at h
      exact .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · have same : constantRegion call = constantRegion (productAnchor base original) := by
        simp only [constantRegion,poolAddress,target]
      have h : (constantRegion (productAnchor base original)).Contains p := same ▸ constants
      exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact operands.1.elim (left p) (right p)
  · exact .inr (exclusive _ owned)

theorem sum_scope_embedded {base : Addr} {original s call : CPU} {i : Fin 10}
    (position : s.reg 2#5 = original.reg 2#5 - 448#64)
    (point : s.reg 9#5 = original.reg 10#5)
    (entry : FieldArguments i base s call)
    (stackValid : (fullStack original).Valid) (pointValid : (originalPoint original).Valid) :
    (∀ p, (Crypto.BlsFpAdd.RISCV64.Standard.scopeAt (sumBase base) call).protected p →
      (scopeAt base original).protected p) ∧
    (∀ p, (Crypto.BlsFpAdd.RISCV64.Standard.scopeAt (sumBase base) call).exclusive p →
      (scopeAt base original).exclusive p) := by
  obtain ⟨left,right,output⟩ := field_operands_embedded position point entry stackValid pointValid
  have exclusive (p : Addr) (hit : (Crypto.BlsFpAdd.RISCV64.Standard.scopeAt (sumBase base) call).exclusive p) :
      (scopeAt base original).exclusive p := .inl (output _ hit)
  refine ⟨?_,exclusive⟩
  intro p hit
  rcases hit with shared | owned
  · rcases shared with code | operands | modulus
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl code))))))))
    · exact operands.1.elim (left p) (right p)
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr modulus))))))))
  · exact .inr (exclusive _ owned)

#print axioms product_scope_embedded
#print axioms sum_scope_embedded
#print axioms field_operands_embedded
#print axioms scalar_fixed_pc
#print axioms scalar_scope_embedded

end Crypto.BlsG1InSubgroup.RISCV64
