import Proofs.BlsG1InSubgroup.X86ScalarLiteral
import Proofs.BlsG1InSubgroup.X86FieldReplay
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Mul.Standard.X86_64 (callerOwned stackAndLink entryLink)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

set_option maxRecDepth 16000

def fullStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 2280#64,2288⟩

def ownedStack (s : Cpu) : Region := slice (fullStack s) 0 2280
def callerLink (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def nestedLink (s : Cpu) : Region := slice (fullStack s) 1880 8
def wrapperStack (s : Cpu) : Region := slice (fullStack s) 1888 392

def scalarFirst (s : Cpu) : Region := slice (fullStack s) 2032 144
def scalarSecond (s : Cpu) : Region := slice (fullStack s) 1888 144
def scalarLiteralRegion (base : Val) : Region := ⟨scalarAddress base,32⟩

theorem caller_link_slice (s : Cpu) : callerLink s = slice (fullStack s) 2280 8 := by
  unfold callerLink fullStack slice
  congr 1
  bv_omega

theorem nested_link_base {initial s : Cpu}
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 392#64) :
    s.regs.get .rsp - 8#64 = (nestedLink initial).base := by
  simp only [stack,nestedLink,fullStack,slice]
  bv_omega

theorem scalar_stack {initial child : Cpu}
    (entry : child.regs.get .rsp = initial.regs.get .rsp - 400#64) :
    callerOwned child = slice (fullStack initial) 0 1880 ∧
    stackAndLink child = slice (fullStack initial) 0 1888 ∧ entryLink child = nestedLink initial := by
  simp only [callerOwned, stackAndLink, entryLink, entry, nestedLink, fullStack, slice]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> bv_omega

theorem scalar_register_stack {base : Val} {adx again : Bool} {initial s child : Cpu}
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 392#64)
    (entered : ScalarEntry adx again base s child) :
    child.regs.get .rsp = initial.regs.get .rsp - 400#64 := by
  rw [entered.stack, stack]
  bv_omega

theorem scalar_register_output {base : Val} {adx again : Bool} {initial s child : Cpu}
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 392#64)
    (entered : ScalarEntry adx again base s child) :
    pointRegion (child.regs.get .rdx) = if again then scalarSecond initial else scalarFirst initial := by
  rw [entered.output, stack]
  cases again <;>
    simp only [scalarFirst, scalarSecond, fullStack, slice, pointRegion, if_true, Bool.false_eq_true, if_false] <;>
    congr 1 <;> bv_omega

theorem scalar_register_input {base : Val} {adx again : Bool} {initial s child : Cpu}
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 392#64)
    (entered : ScalarEntry adx again base s child) (point : s.regs.get .rbx = initial.regs.get .rdi) :
    pointRegion (child.regs.get .rdi) =
      if again then scalarFirst initial else pointRegion (initial.regs.get .rdi) := by
  rw [entered.point, point, stack]
  cases again
  · rfl
  · simp only [scalarFirst, fullStack, slice, pointRegion, if_true]
    congr 1
    bv_omega

theorem scalar_stack_alignment {initial child : Cpu}
    (stack : child.regs.get .rsp = initial.regs.get .rsp - 400#64)
    (aligned : (initial.regs.get .rsp).toNat % 16 = 8) : (child.regs.get .rsp).toNat % 16 = 8 := by
  rw [stack, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, aligned]
  decide

theorem field_stack {initial child s : Cpu} {adx : Bool} {base : Val} {site : Fin 10}
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 392#64)
    (entry : FieldEntry adx site base s child) :
    Crypto.BlsFpMul.X86_64.StandardCall.stackRegion child = slice (fullStack initial) 1824 64 ∧
    Crypto.BlsFpMul.X86_64.ADX.stackRegion child = slice (fullStack initial) 1824 64 := by
  have childStack : child.regs.get .rsp = initial.regs.get .rsp - 400#64 := by
    rw [entry.stack, stack]
    bv_omega
  simp only [Crypto.BlsFpMul.X86_64.StandardCall.stackRegion, Crypto.BlsFpMul.X86_64.ADX.stackRegion,
    Crypto.BlsFpMul.X86_64.StandardCall.savedBase, Crypto.BlsFpMul.X86_64.ADX.savedBase,
    childStack, slice, fullStack]
  constructor <;> congr 1 <;> bv_omega

#print axioms scalar_stack
#print axioms scalar_register_output
#print axioms scalar_register_input
#print axioms field_stack

end Crypto.BlsG1InSubgroup.X86_64
