import Proofs.AES128GCMAE.RISCVEntryGrants

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.Poly1305.RISCV64 (savedBase savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot_mem frameSlot_index within_scope)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_read)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append observations_length runDecoded run_core run_append
  run_keeps_register DataGrants data_grants_append)
open Crypto.Reference (gcmRequired gcmAE_reject)

def entryCode : List Op := wrapperEnterCode.map Op.core ++ wrapperReadCode
def finalGuard : List Op := [subtractHeader, checkCount]
def postCapacity (s : CPU) : CPU := checkCapacity.step (wrapperRead s)
def returnCode : List Op := wrapperLeaveCode.map Op.core

def guardEvents (s : CPU) : List (List Access) :=
  (observations entryCode s ++ observations [checkCapacity] (wrapperRead s)) ++
    if (wrapperOutputCapacity s).toNat < 40 then [] else observations finalGuard (postCapacity s)

def rejectionEvents (s : CPU) : List (List Access) := guardEvents s ++ observations returnCode (wrapperGuard s)

set_option maxRecDepth 11000 in
theorem boundary_fragments :
    checkFragment 0 entryCode = true ∧ checkFragment 0x50 [checkCapacity] = true ∧
    checkFragment 0x54 finalGuard = true ∧ checkFragment 0x244 returnCode = true := by
  decide +kernel

private theorem saved_slot (slot : Crypto.HMACSHA256.RISCV64.FrameSlot) (present : slot ∈ frameSlots) :
    ∃ i : Fin 13, Crypto.HMACSHA256.RISCV64.frameSlot i.val = slot := by
  rw [show frameSlots = (List.range 13).map Crypto.HMACSHA256.RISCV64.frameSlot by decide +kernel] at present
  obtain ⟨i, found, same⟩ := List.mem_map.mp present
  exact ⟨⟨i, List.mem_range.mp found⟩, same⟩

set_option maxRecDepth 10000 in
theorem entry_grants {base : Addr} (call : Invocation base) : DataGrants entryCode call.cpu := by
  unfold entryCode
  rw [data_grants_append, run_core]
  refine ⟨wrapper_enter_data _ ?_, ?_⟩
  · intro slot held
    obtain ⟨i, rfl⟩ := saved_slot slot held
    have almost : (wrapperStack call.cpu + savedOffset 816 (Crypto.HMACSHA256.RISCV64.frameSlot i.val)).toNat % 8 = 0 := by
      apply aligned_offset _ _ 8 (by decide)
      · have := workspace_aligned call
        omega
      · simp only [savedOffset, frameSlot_index]
        omega
    have position : wrapperStack call.cpu + savedOffset 816 (Crypto.HMACSHA256.RISCV64.frameSlot i.val) =
        savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) := by
      rw [savedOffset, frameSlot_index, BitVec.ofNat_add, ← BitVec.add_assoc, wrapper_saved_base]
    rw [position] at almost
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, position, almost, beq_self_eq_true, Bool.true_and]
    exact saved_write call i
  · change DataGrants wrapperReadCode (wrapperEnter call.cpu)
    obtain ⟨regs, mem, _⟩ := wrapper_enter_effect call.cpu
    have keeps (r : Reg) (different : r ≠ 2#5) : (wrapperEnter call.cpu).reg r = call.cpu.reg r := by
      unfold Crypto.RISCV64.CPU.reg
      rw [show (wrapperEnter call.cpu).regs = _ from regs]
      change (call.cpu.put 2#5 (wrapperStack call.cpu)).reg r = call.cpu.reg r
      rw [Crypto.RISCV64.reg_put, if_neg different]
      split
      · rename_i zero
        rw [zero, Crypto.RISCV64.reg_zero]
      · rfl
    have count := caller_region_read _ _ call.inputAccess.valid call.inputAccess.bytes 16 8 (input_header call)
    have output := caller_region_read _ _ call.outputAccess.valid call.outputAccess.bytes 0 8
      (by change 0 + 8 ≤ call.outputExtent; exact call.headers)
    have countAlign : (call.cpu.reg 12#5 + 16#64).toNat % 8 = 0 :=
      aligned_offset _ 16 8 (by decide) call.inputAligned (by decide)
    have shape : (wrapperEnter call.cpu).mem = wrapperSavedMemory call.cpu := mem
    apply wrapper_read_data
    · rw [keeps 12#5 (by decide)]
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes, countAlign, beq_self_eq_true, Bool.true_and, shape]
      exact writeWords_canRead _ _ _ _ _ _ count
    · rw [keeps 14#5 (by decide)]
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes, call.outputAligned, beq_self_eq_true, Bool.true_and, shape]
      apply writeWords_canRead
      simpa only [outputBuffer, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using output

set_option maxRecDepth 10500 in
theorem return_grants {base : Addr} (call : Invocation base) {s : CPU}
    (stack : s.reg 2#5 = wrapperStack call.cpu) (reads : ∀ i : Fin 13,
      s.mem.canRead (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true) : DataGrants returnCode s := by
  apply wrapper_leave_data
  intro slot held
  obtain ⟨i, rfl⟩ := saved_slot slot held
  have position : frameSlotAddress 816 s (Crypto.HMACSHA256.RISCV64.frameSlot i.val) =
      savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) := by
    rw [frameSlotAddress, stack, savedOffset, frameSlot_index, BitVec.ofNat_add, ← BitVec.add_assoc, wrapper_saved_base]
  have aligned : (frameSlotAddress 816 s (Crypto.HMACSHA256.RISCV64.frameSlot i.val)).toNat % 8 = 0 := by
    unfold frameSlotAddress
    rw [stack]
    apply aligned_offset _ _ 8 (by decide)
    · have := workspace_aligned call
      omega
    · simp only [savedOffset, frameSlot_index]
      omega
  rw [position] at aligned
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, position, aligned, beq_self_eq_true, Bool.true_and]
  exact reads i

theorem capacity_position {base : Addr} (call : Invocation base) : (postCapacity call.cpu).pc =
    if (wrapperOutputCapacity call.cpu).toNat < 40 then wrapperPC base 0x244 else wrapperPC base 0x54 := by
  let ready := wrapperRead call.cpu
  obtain ⟨_, cap, header, pc⟩ := wrapper_read_effect base call.cpu call.pc (wrapper_header_read call)
  change (checkCapacity.step ready).pc = _
  simp [checkCapacity, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, BitVec.ult, show ready.reg 5#5 = _ from cap, show ready.reg 6#5 = _ from header,
    show ready.pc = _ from pc, Crypto.RISCV64.CPU.advance, wrapper_pc_plus]
  split <;> rfl

private theorem kept_image {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)}
    (run : Serial base call.cpu events s) : Code base s :=
  run.keeps_code call.wrapperCode (fun i fits =>
    (allPerm_true_iff _ _ _ _).mp call.wrapperPlacement.executable i (by omega))

private theorem guard_path (ready : CPU) :
    runGuard ready = if (checkCapacity.step ready).pc = ready.pc + 4#64 then
      runDecoded finalGuard (checkCapacity.step ready) else checkCapacity.step ready := by
  simp only [runGuard, finalGuard, runDecoded, List.foldl_cons, List.foldl_nil]

private theorem boundary_read (s : CPU) : runDecoded entryCode s = wrapperRead s := by
  rw [entryCode, run_append, run_core]
  rfl

private theorem boundary_guard (s : CPU) : wrapperGuard s = runGuard (wrapperRead s) := rfl

attribute [local irreducible] wrapperRead wrapperGuard

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem guard_native {base : Addr} (call : Invocation base) :
    Serial base call.cpu (guardEvents call.cpu) (wrapperGuard call.cpu) ∧ (guardEvents call.cpu).length ≤ 26 := by
  let s := call.cpu
  let ready := wrapperRead s
  let first := postCapacity s
  have read : runDecoded entryCode s = ready := boundary_read s
  have entered := wrapper_fragment_data boundary_fragments.1 call.pc call.wrapperCode call.aligned call.wrapperPlacement
    call.permissions call.ram (entry_grants call)
  rw [read] at entered
  obtain ⟨_, _, _, cursor⟩ := wrapper_read_effect base s call.pc (wrapper_header_read call)
  have firstRun := wrapper_fragment_data boundary_fragments.2.1 cursor (kept_image call entered) call.aligned
    (entered.keeps_placement call.wrapperPlacement) (call.permissions.preserved entered.keeps_permission) call.ram
    (wrapper_capacity_data ready)
  have normalized : Serial base ready (observations [checkCapacity] ready) first := firstRun
  have front := entered.append normalized
  have next : ready.pc + 4#64 = wrapperPC base 0x54 := by rw [show ready.pc = _ from cursor, wrapper_pc_plus]
  have shape : wrapperGuard s = if first.pc = ready.pc + 4#64 then runDecoded finalGuard first else first := by
    exact (boundary_guard s).trans (guard_path ready)
  have small : (guardEvents s).length ≤ 26 := by
    unfold guardEvents
    by_cases under : (wrapperOutputCapacity s).toNat < 40 <;>
      simp only [under, if_true, if_false, List.append_nil, List.length_append, observations_length] <;> decide +kernel
  refine ⟨?_, small⟩
  by_cases under : (wrapperOutputCapacity s).toNat < 40
  · have apart : wrapperPC base 0x244 ≠ wrapperPC base 0x54 := fun h =>
      (by decide : 0x244#64 ≠ 0x54#64) ((BitVec.add_right_inj base).mp h)
    have stop : wrapperGuard s = first := by rw [shape, show first.pc = _ from capacity_position call, if_pos under, next, if_neg apart]
    rw [guardEvents, if_pos under, List.append_nil, stop]
    exact front
  · have atCount : first.pc = wrapperPC base 0x54 := by rw [show first.pc = _ from capacity_position call, if_neg under]
    have after : wrapperGuard s = runDecoded finalGuard first := by rw [shape, if_pos (atCount.trans next.symm)]
    have rest := wrapper_fragment_data boundary_fragments.2.2.1 atCount (kept_image call front) call.aligned
      (front.keeps_placement call.wrapperPlacement) (call.permissions.preserved front.keeps_permission) call.ram
      (wrapper_count_data first)
    rw [guardEvents, if_neg under, after]
    exact front.append rest

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3300000 in
theorem reject_serial {base : Addr} (call : Invocation base) (short : (wrapperOutputCapacity call.cpu).toNat < gcmRequired call.plaintext) :
    Serial base call.cpu (rejectionEvents call.cpu) (executeReject call.cpu) ∧
    WrapperRejectionResult call.cpu (executeReject call.cpu) ∧ (rejectionEvents call.cpu).length ≤ 41 := by
  let s := call.cpu
  let ready := wrapperGuard s
  have tooSmall : (wrapperOutputCapacity s).toNat < 40 + (wrapperInputCount s).toNat := by
    rw [input_count call]
    change (wrapperOutputCapacity call.cpu).toNat < 40 + call.plaintext.bytes.size
    unfold gcmRequired at short
    omega
  obtain ⟨front, bound⟩ := guard_native call
  have entry := (wrapper_guard_effect base s call.pc (wrapper_header_read call)).1
  obtain ⟨cursor, result⟩ := wrapper_reject_effect base s call.pc (wrapper_header_read call) call.link tooSmall
  have back := wrapper_fragment_data boundary_fragments.2.2.2 cursor (kept_image call front) call.aligned
    (front.keeps_placement call.wrapperPlacement) (call.permissions.preserved front.keeps_permission) call.ram
    (return_grants call entry.stack (fun i => by
      rw [show ready.mem = _ from entry.memory]
      exact writeWords_canRead _ _ _ _ _ _ (saved_read call i)))
  rw [returnCode, run_core] at back
  have complete : Serial base ready (observations returnCode ready) (executeReject s) := by
    rw [executeReject, wrapperReturn]
    exact back
  exact ⟨front.append complete, result, by
    rw [rejectionEvents, List.length_append, observations_length]
    have : returnCode.length = 15 := rfl
    omega⟩

end Crypto.AES128GCMAE.RISCV64
