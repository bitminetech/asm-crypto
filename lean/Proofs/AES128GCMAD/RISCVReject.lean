import Proofs.AES128GCMAD.RISCVRestore

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (DataGrants runDecoded observations)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack wrapperSavedMemory wrapperOutputCapacity)

structure EarlyRejection {base : Addr} (call : Invocation base) (s : CPU) (status : Addr) : Prop where
  pc : s.pc = wrapperPC base 0x278
  stack : s.reg 2#5 = wrapperStack call.cpu
  statusReg : s.reg 10#5 = status
  memory : s.mem = wrapperSavedMemory call.cpu

def shortEvents (s : CPU) : List (List Access) :=
  observations entryCode s ++ observations [checkSealed] (readSealed s)

def afterCapacityCheck (s : CPU) : CPU := checkCapacity.step (afterOutputHeader s)

def smallTail (s : CPU) (belowHeader : Bool) : List (List Access) :=
  observations [checkCapacity] s ++
    if belowHeader then [] else observations [subtractHeader, checkCount] (checkCapacity.step s)

def smallEvents (s : CPU) (belowHeader : Bool) : List (List Access) :=
  capacityEvents s ++ smallTail (afterOutputHeader s) belowHeader

private theorem run_one (op : Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    runDecoded [op] s = op.step s := rfl

attribute [local irreducible] runDecoded

set_option maxRecDepth 11000 in
private theorem short_from_entry {base : Addr} (call : Invocation base) (short : call.sealed.bytes.size < 16)
    {s : CPU} (start : Serial base call.cpu (observations entryCode call.cpu) s) (header : SealedHeader call s) :
    Serial base call.cpu (observations entryCode call.cpu ++ observations [checkSealed] s) (sealedGuard s) ∧
      EarlyRejection call (sealedGuard s) 3#64 := by
  let after := sealedGuard s
  have length : (s.reg 22#5).toNat = call.sealed.bytes.size := by rw [header.count, input_count call]
  have taken : checkSealed.step s = {s with pc := s.pc + 0x22e#64} := by
    rw [checkSealed, branch_step, header.tag, length]
    exact if_pos short
  have result : after = checkSealed.step s := by
    change sealedGuard s = _
    rw [sealedGuard, if_neg]
    intro matchPC
    rw [taken] at matchPC
    exact (by decide : 0x22e#64 ≠ 4#64) ((BitVec.add_right_inj s.pc).mp matchPC)
  have branch := wrapper_fragment_data frame_code_bound.2.1 header.pc (start.keeps_wrapper call) call.aligned
    (start.keeps_placement call.wrapperPlacement) (call.permissions.preserved start.keeps_permission) call.ram
    (show DataGrants [checkSealed] s from ⟨rfl, trivial⟩)
  rw [run_one] at branch
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [show sealedGuard s = _ from result]
    exact start.append branch
  · change after.pc = _
    rw [result, taken]
    change s.pc + 0x22e#64 = _
    rw [header.pc, wrapper_pc_plus]
  · change after.reg 2#5 = _
    rw [result, taken]
    exact header.stack
  · change after.reg 10#5 = _
    rw [result, taken]
    exact header.status
  · change after.mem = _
    rw [result, taken]
    exact header.memory

theorem short_native {base : Addr} (call : Invocation base) (short : call.sealed.bytes.size < 16) :
    Serial base call.cpu (shortEvents call.cpu) (afterTagLength call.cpu) ∧
      EarlyRejection call (afterTagLength call.cpu) 3#64 := by
  obtain ⟨start, header⟩ := read_sealed_native call
  exact short_from_entry call short start header

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem small_from_header {base : Addr} (call : Invocation base) {before : CPU} {prior : List (List Access)}
    (start : Serial base call.cpu prior before) (header : CapacityHeader call before) (status : before.reg 10#5 = 1#64)
    (short : (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)) :
    Serial base call.cpu (prior ++ smallTail before (decide ((wrapperOutputCapacity call.cpu).toNat < 24)))
      (capacityGuard before) ∧ EarlyRejection call (capacityGuard before) 1#64 := by
  let next := checkCapacity.step before
  have branch := wrapper_fragment_data frame_code_bound.2.2.2.2.1 header.pc (start.keeps_wrapper call) call.aligned
    (start.keeps_placement call.wrapperPlacement) (call.permissions.preserved start.keeps_permission) call.ram
    (show DataGrants [checkCapacity] before from ⟨rfl, trivial⟩)
  rw [run_one] at branch
  have result := capacity_guard_effect before header.minimum
  have pc : (capacityGuard before).pc = wrapperPC base 0x278 := by
    rw [result.1, header.value, header.work.count, if_pos short, header.pc, wrapper_pc_plus]
  have saved : EarlyRejection call (capacityGuard before) 1#64 := by
    exact ⟨pc, result.2.2.1.trans header.stack, result.2.2.2.trans status,
      result.2.1.trans header.mem⟩
  refine ⟨?_, saved⟩
  have stepForm : next = if (wrapperOutputCapacity call.cpu).toNat < 24 then {before with pc := before.pc + 0x21e#64}
      else before.advance 4 := by
    simp only [next, checkCapacity, branch_step, header.value, header.minimum, BitVec.reduceToNat]
  by_cases small : (wrapperOutputCapacity call.cpu).toNat < 24
  · have same : capacityGuard before = next := by
      rw [capacityGuard]
      change (if next.pc = before.pc + 4#64 then _ else next) = next
      rw [if_neg]
      rw [stepForm, if_pos small]
      exact fun h => (by decide : 0x21e#64 ≠ 4#64) ((BitVec.add_right_inj before.pc).mp h)
    simpa only [same, smallTail, decide_eq_true small, if_pos rfl, List.append_nil] using start.append branch
  · have nextPc : next.pc = wrapperPC base 0x5e := by
      rw [stepForm, if_neg small, Crypto.RISCV64.pc_advance, header.pc, wrapper_pc_plus]
    have through : Serial base call.cpu _ next := start.append branch
    have last := wrapper_fragment_data frame_code_bound.2.2.2.2.2.1 nextPc (through.keeps_wrapper call) call.aligned
      (through.keeps_placement call.wrapperPlacement) (call.permissions.preserved through.keeps_permission) call.ram
      (show DataGrants [subtractHeader, checkCount] next from ⟨rfl, rfl, trivial⟩)
    have same : capacityGuard before = runDecoded [subtractHeader, checkCount] next := by
      rw [capacityGuard]
      change (if next.pc = before.pc + 4#64 then _ else next) = _
      rw [if_pos (by rw [stepForm, if_neg small]; rfl)]
      unfold runDecoded
      rfl
    simp only [same, smallTail, decide_eq_false_iff_not.mpr small, if_neg (by decide : (false : Bool) ≠ true)]
    exact start.append (branch.append last)

theorem small_native {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (short : (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)) :
    Serial base call.cpu (smallEvents call.cpu (decide ((wrapperOutputCapacity call.cpu).toNat < 24)))
      (afterGuards call.cpu) ∧ EarlyRejection call (afterGuards call.cpu) 1#64 := by
  obtain ⟨start, header⟩ := read_capacity_native call hasTag
  exact small_from_header call start header (output_header_status (afterTagLength call.cpu)) short

end Crypto.AES128GCMAD.RISCV64
