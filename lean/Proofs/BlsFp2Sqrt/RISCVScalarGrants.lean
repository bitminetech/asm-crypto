import Proofs.BlsFp2Sqrt.RISCVScalarOperands

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64.StandardCall (Footprints CallGrants)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFp2Square.RISCV64 (ReadWindow WriteWindow)

set_option maxRecDepth 16000

def multiplyFrame (s : CPU) : Region := regionSlice (frame s) 1040 80

theorem multiplier_frame {base : Addr} {c : Invocation base} {s : CPU} (sp : s.reg 2#5 = (workArea c.cpu).base) :
    stackRegion s = multiplyFrame c.cpu := by
  unfold stackRegion savedStack
  change (⟨s.reg 2#5 - 80#64, 80⟩ : Region) = _
  rw [sp]
  change (⟨(frame c.cpu).base + 1120#64 - 80#64, 80⟩ : Region) = ⟨(frame c.cpu).base + 1040#64, 80⟩
  have equal (a : Addr) : a + 1120#64 - 80#64 = a + 1040#64 := by bv_omega
  exact congrArg (fun a => (⟨a, 80⟩ : Region)) (equal _)

theorem mul_in_child {base : Addr} (c : Invocation base) (p : Addr) (h : (multiplyFrame c.cpu).Contains p) :
    (childFrame c.cpu).Contains p := by
  have same : multiplyFrame c.cpu = regionSlice (childFrame c.cpu) 1040 80 := by
    change (⟨(frame c.cpu).base + 1040#64, 80⟩ : Region) =
      ⟨(frame c.cpu).base + 0#64 + 1040#64, 80⟩
    rw [BitVec.add_zero]
  rw [same] at h
  exact regionSlice_inside _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 0+1120 ≤ 1424; decide))
    (by change 1040+80 ≤ 1120; decide) p h

private theorem mul_stack_valid {base : Addr} (c : Invocation base) : (multiplyFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1040 + 80 ≤ 1424; decide)

private theorem mul_stack_aligned {base : Addr} (c : Invocation base) :
    (multiplyFrame c.cpu).base.toNat % 8 = 0 := by
  change ((frame c.cpu).base + 1040#64).toNat % 8 = 0
  have aligned := frame_aligned c
  simp only [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  change ((frame c.cpu).base.toNat + 1040) % 8 = 0
  omega

private theorem right_apart {base : Addr} (c : Invocation base) (i : Site) :
    (childFrame c.cpu).Disjoint (rightArea base c.cpu i) := by
  unfold rightArea
  split
  · exact fun p h => c.separated p (.inl (child_inside c p h.1)) (.inr (.inl (.inr (.inl h.2))))
  · exact operand_separate c (rightPointer i)

theorem operands_disjoint {base : Addr} (c : Invocation base) (i : Site) (kind : scalarSites i) :
    (slot c.cpu (destination i)).Disjoint (operandArea base c.cpu (site i).firstArg) ∧
    (slot c.cpu (destination i)).Disjoint (rightArea base c.cpu i) := by
  have dist : (site i).firstArg ≠ .work (destination i) ∧ rightPointer i ≠ .work (destination i) := by
    fin_cases i <;> first | decide +kernel | cases kind <;> contradiction
  refine ⟨operand_disjoint c _ _ dist.1, ?_⟩
  unfold rightArea
  split
  · exact fun p h => c.separated p (.inl (slot_inside c _ h.1)) (.inr (.inl (.inr (.inl h.2))))
  · exact operand_disjoint c _ _ dist.2

theorem multiply_footprints {base : Addr} {c : Invocation base} {s : CPU} {i : Site} (here : ScalarAt c i s) (kind : scalarSites i)
    (stack : s.reg 2#5 = (workArea c.cpu).base) (pc : s.pc = multiplyAt base) : Footprints s := by
  have spill := multiplier_frame stack
  have src : BlsFpMul.RISCV64.StandardCall.leftRegion s = operandArea base c.cpu (site i).firstArg := by
    unfold BlsFpMul.RISCV64.StandardCall.leftRegion
    rw [here.lhs]
    cases (site i).firstArg <;> rfl
  have rhs : BlsFpMul.RISCV64.StandardCall.rightRegion s = rightArea base c.cpu i := by
    unfold BlsFpMul.RISCV64.StandardCall.rightRegion
    rw [here.rhs]
    unfold rightArea
    split
    · rfl
    · cases rightPointer i <;> rfl
  have dst : BlsFpMul.RISCV64.StandardCall.resultRegion s = slot c.cpu (destination i) := by
    unfold BlsFpMul.RISCV64.StandardCall.resultRegion; rw [here.dst]; rfl
  have pool : BlsFpMul.RISCV64.StandardCall.constantRegion s = poolArea base := by
    unfold BlsFpMul.RISCV64.StandardCall.constantRegion; rw [pool_address_mul pc]; rfl
  refine ⟨spill.symm ▸ mul_stack_valid c, dst.symm ▸ (slot_window c _).extent,
    src.symm ▸ (operand_window c _).extent, rhs.symm ▸ (right_window c i).extent, pool.symm ▸ c.pool.extent,
    ?_, ?_, ?_, ?_, dst.symm ▸ src.symm ▸ (operands_disjoint c i kind).1, dst.symm ▸ rhs.symm ▸ (operands_disjoint c i kind).2⟩
  · exact fun p h => child_disjoint_slot c _ p ⟨mul_in_child c p (spill ▸ h.1), dst ▸ h.2⟩
  · exact fun p h => operand_separate c _ p ⟨mul_in_child c p (spill ▸ h.1), src ▸ h.2⟩
  · exact fun p h => right_apart c i p ⟨mul_in_child c p (spill ▸ h.1), rhs ▸ h.2⟩
  · intro p h
    exact c.separated p (.inl (child_inside c p (mul_in_child c p (spill ▸ h.1))))
      (.inr (.inl (.inr (.inr (.inr (.inr (.inl (pool ▸ h.2))))))))

private theorem read_left {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (i : Site) :
    ReadWindow (operandArea base c.cpu (site i).firstArg) s.mem :=
  range_read (operand_window c _).extent (operand_window c _).aligned (operand_read ctx _)

private theorem read_right {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (i : Site) :
    ReadWindow (rightArea base c.cpu i) s.mem :=
  range_read (right_window c i).extent (right_window c i).aligned (right_read ctx i)

private theorem write_result {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (i : Site) :
    WriteWindow (slot c.cpu (destination i)) s.mem :=
  range_write ((slot_window c _).extent) (slot_window c _).aligned (fun p h => ctx.canWrite p (c.writeStack p (slot_inside c _ h)))

private theorem read_pool {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    ReadWindow (poolArea base) s.mem :=
  range_read c.pool.extent c.pool.aligned (fun p h => ctx.canRead p (c.readConstants p (.inr (.inr (.inr (.inr (.inl h)))))))

theorem multiply_grants {base : Addr} {c : Invocation base} {s : CPU} {i : Site}
    (here : ScalarAt c i s) (ctx : Context c s) (stack : s.reg 2#5 = (workArea c.cpu).base) (pc : s.pc = multiplyAt base) :
    BlsFpMul.RISCV64.StandardCall.CallGrants s := by
  have spilled : savedStack s = (multiplyFrame c.cpu).base := congrArg Region.base (multiplier_frame stack)
  have read : ReadWindow (multiplyFrame c.cpu) s.mem :=
    range_read (mul_stack_valid c) (mul_stack_aligned c) (fun p h => ctx.canRead p (c.readStack p (child_inside c p (mul_in_child c p h))))
  have write : WriteWindow (multiplyFrame c.cpu) s.mem :=
    range_write (mul_stack_valid c) (mul_stack_aligned c) (fun p h => ctx.canWrite p (c.writeStack p (child_inside c p (mul_in_child c p h))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off align fits
    rw [here.lhs]
    exact read_left ctx i off align (by cases (site i).firstArg <;> exact fits)
  · intro off align fits
    rw [here.rhs]
    exact read_right ctx i off align (by unfold rightArea; split; exact fits; cases rightPointer i <;> exact fits)
  · intro off align fits
    rw [pool_address_mul pc]; exact read_pool ctx off align fits
  · intro off align fits
    rw [here.dst]; exact write_result ctx i off align fits
  · intro off align fits
    rw [spilled]; exact read off align (by change off + 8 ≤ 80; omega)
  · intro off align fits
    rw [spilled]; exact write off align (by change off + 8 ≤ 80; omega)

theorem addition_grants {base : Addr} {c : Invocation base} {s : CPU} {i : Site}
    (here : ScalarAt c i s) (ctx : Context c s) (pc : s.pc = additionAt base) :
    BlsFpAdd.RISCV64.Standard.EntryGrants s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off align fits
    have addr : s.reg 10#5 = (operandArea base c.cpu (site i).firstArg).base := here.lhs
    rw [addr]
    exact read_left ctx i off align (by cases (site i).firstArg <;> exact fits)
  · intro off align fits
    have addr : s.reg 11#5 = (rightArea base c.cpu i).base := here.rhs
    rw [addr]
    exact read_right ctx i off align (by unfold rightArea; split; exact fits; cases rightPointer i <;> exact fits)
  · intro off align fits
    rw [pool_address_add pc]
    exact range_read c.direct.extent c.direct.aligned (fun p h => ctx.canRead p
      (c.readConstants p (.inr (.inr (.inr (.inr (.inr h))))))) off align fits
  · intro off align fits
    have addr : s.reg 12#5 = (slot c.cpu (destination i)).base := here.dst
    rw [addr]; exact write_result ctx i off align fits

end Crypto.BlsFp2Sqrt.RISCV64
