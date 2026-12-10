import Proofs.BlsG1Add.RISCVStandardMulStage

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (modulusWords modulus Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp12Conjugate (slice_valid)


theorem mul_footprints {base : Addr} (c : Invocation base) {output : Fin 15} {a b : Operand} {s : CPU}
    (atLeaf : AtLeaf c.cpu ⟨.mul,output,a,b⟩ s)
    (leftApart : a ≠ .temporary output) (rightApart : b ≠ .temporary output) :
    Crypto.BlsFpMul.RISCV64.StandardCall.Footprints s ∧
      Crypto.Kzg.FrMul.RISCV64.stackRegion s = (layout c.cpu).spill ∧
      Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress s = (poolRegion c.cpu .mul).base := by
  have valid := layout_valid c
  have tableAddr : Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress s = (poolRegion c.cpu .mul).base := by
    rw [Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress, atLeaf.pc]
    simp only [imageFor, Image.addr, Crypto.BlsG1Add.StandardImage.riscvMulDelta, poolRegion,
      Crypto.BlsFpMul.Standard.riscvModulusOffset]
    bv_omega
  have spill : Crypto.Kzg.FrMul.RISCV64.stackRegion s = (layout c.cpu).spill := by
    unfold Crypto.Kzg.FrMul.RISCV64.stackRegion Crypto.Kzg.FrMul.RISCV64.savedStack
    rw [atLeaf.stack]
    change (⟨c.cpu.reg 2-832#64-80#64,80⟩ : Region) = ⟨c.cpu.reg 2-912#64,80⟩
    have addr : c.cpu.reg 2-832#64-80#64 = c.cpu.reg 2-912#64 := by bv_omega
    rw [addr]
  have areaA : Crypto.BlsFpMul.RISCV64.StandardCall.leftRegion s = a.region (layout c.cpu) := by
    have w := (operand_extent valid a).2.1
    change (⟨s.reg 10,48⟩ : Region) = a.region (layout c.cpu)
    rw [atLeaf.left, ← w]
  have areaB : Crypto.BlsFpMul.RISCV64.StandardCall.rightRegion s = b.region (layout c.cpu) := by
    have w := (operand_extent valid b).2.1
    change (⟨s.reg 11,48⟩ : Region) = b.region (layout c.cpu)
    rw [atLeaf.right, ← w]
  have out : Crypto.BlsFpMul.RISCV64.StandardCall.resultRegion s = workSlot (layout c.cpu) output := by
    unfold Crypto.BlsFpMul.RISCV64.StandardCall.resultRegion
    rw [atLeaf.destination]
    rfl
  have poolEq : Crypto.BlsFpMul.RISCV64.StandardCall.constantRegion s = poolRegion c.cpu .mul := by
    unfold Crypto.BlsFpMul.RISCV64.StandardCall.constantRegion
    rw [tableAddr]
    rfl
  have spillValid : (layout c.cpu).spill.Valid := by
    rw [spill_slice]
    exact slice_valid _ _ _ c.stackValid (by change 592+80≤1504; decide) (by decide)
  have poolSafe : (layout c.cpu).spill.Disjoint (poolRegion c.cpu .mul) :=
    fun p both => c.stackPool .mul p ⟨spill_inside c p both.1,both.2⟩
  refine ⟨?_, spill, tableAddr⟩
  constructor
  · rwa [spill]
  · rw [out]; exact workSlot_valid valid _
  · rw [areaA]; exact (operand_extent valid a).1
  · rw [areaB]; exact (operand_extent valid b).1
  · rw [poolEq]; exact c.poolValid .mul
  · rw [spill,out]; exact (operand_extent valid (.temporary output)).2.2
  · rw [spill,areaA]; exact (operand_extent valid a).2.2
  · rw [spill,areaB]; exact (operand_extent valid b).2.2
  · rw [spill,poolEq]; exact poolSafe
  · rw [out,areaA]; exact fun p h => operand_output_disjoint valid a output leftApart p h.symm
  · rw [out,areaB]; exact fun p h => operand_output_disjoint valid b output rightApart p h.symm


theorem mul_grants {base : Addr} (c : Invocation base) {output : Fin 15} {a b : Operand} {s : CPU}
    (atLeaf : AtLeaf c.cpu ⟨.mul,output,a,b⟩ s)
    (spill : Crypto.Kzg.FrMul.RISCV64.stackRegion s = (layout c.cpu).spill)
    (table : Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress s = (poolRegion c.cpu .mul).base)
    (windows : Windows (layout c.cpu) (poolRegion c.cpu .mul) s.mem) :
    Crypto.BlsFpMul.RISCV64.StandardCall.CallGrants s := by
  have stackAddr : Crypto.Kzg.FrMul.RISCV64.savedStack s = (layout c.cpu).spill.base := congrArg Region.base spill
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off aligned fits; rw [atLeaf.left]
    exact operand_reads windows a off aligned ((operand_extent (layout_valid c) a).2.1.symm ▸ fits)
  · intro off aligned fits; rw [atLeaf.right]
    exact operand_reads windows b off aligned ((operand_extent (layout_valid c) b).2.1.symm ▸ fits)
  · intro off aligned fits; rw [table]; exact windows.table off aligned fits
  · intro off aligned fits; rw [atLeaf.destination]; exact result_writes windows output off aligned fits
  · intro off aligned fits; rw [stackAddr]; exact windows.spillRead off aligned (by change _ ≤ 80; omega)
  · intro off aligned fits; rw [stackAddr]; exact windows.spillWrite off aligned (by change _ ≤ 80; omega)

theorem mul_inputs {base : Addr} (c : Invocation base) {output : Fin 15} {a b : Operand} {s : CPU}
    (atLeaf : AtLeaf c.cpu ⟨.mul,output,a,b⟩ s)
    (foot : Crypto.BlsFpMul.RISCV64.StandardCall.Footprints s)
    (table : Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress s = (poolRegion c.cpu .mul).base)
    (pool : readLimbs s.mem (poolRegion c.cpu .mul).base = modulusWords)
    (inverse : s.mem.read64 ((poolRegion c.cpu .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (right : operandValue (layout c.cpu) s.mem b < modulus) :
    Crypto.BlsFpMul.RISCV64.StandardCall.Inputs s := by
  have tableWords := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside s foot.stack _ foot.constants foot.constantsSeparate
    (by change 48 ≤ 56; decide)
  have inv := Crypto.Kzg.FrMul.RISCV64.read_outside_stack s foot.stack _ foot.constants foot.constantsSeparate 48
    (by change 56 ≤ 56; decide)
  have rhs := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside s foot.stack _ foot.right foot.rightSeparate (by change 48 ≤ 48; decide)
  have poolEq : Crypto.BlsFpMul.RISCV64.StandardCall.constantRegion s = poolRegion c.cpu .mul := by
    unfold Crypto.BlsFpMul.RISCV64.StandardCall.constantRegion; rw [table]; rfl
  rw [poolEq] at tableWords inv
  refine ⟨?_, ?_, ?_⟩
  · rw [table]; exact tableWords.trans pool
  · rw [table]; exact inv.trans inverse
  · have readEq (m : Crypto.RISCV64.Memory) (p : Addr) : readLimbs m p = readWords m p := by unfold readWords; rfl
    have reduced : (readLimbs s.mem (s.reg 11)).value < modulus := by rw [atLeaf.right, readEq]; exact right
    exact (congrArg Words.value rhs).symm ▸ reduced

end Crypto.BlsG1Add.Standard.RISCV64
