import Proofs.AES128GCMAD.RISCVEntry
import Proofs.AES128GCMAE.RISCVReturn

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Poly1305.RISCV64 (savedBase savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_read)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded run_core run_append DataGrants data_grants_append)
open Crypto.AES128GCMAE.RISCV64 (wrapperEnterCode wrapperLeaveCode wrapperEnter wrapper_enter_effect wrapperSavedMemory
  wrapperStack wrapper_saved_base wrapper_enter_data wrapper_leave_data)

def entryCode : List Op := wrapperEnterCode.map Op.core ++ readSealedArgs
def returnCode : List Op := wrapperLeaveCode.map Op.core

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

set_option maxRecDepth 10000 in
private theorem sealed_args_data (s : CPU)
    (count : (Access.read (s.reg 12#5 + 16#64) .double).permitted s.mem = true) :
    DataGrants readSealedArgs s := by
  change DataGrants [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 19 0 12) 2,
    scalar (.add 20 0 13) 2, scalar (.add 21 0 14) 2, scalar (.addi 10 0 3) 2,
    scalar (.load .double 22 19 16) 4, scalar (.addi 6 0 16) 2] s
  simp (config := {decide := true}) [scalar, DataGrants, Op.step, Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.Width.load, show s.reg 0#5 = 0#64 from rfl, count]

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
  · change DataGrants readSealedArgs (wrapperEnter call.cpu)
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
    have countAlign : (call.cpu.reg 12#5 + 16#64).toNat % 8 = 0 :=
      aligned_offset _ 16 8 (by decide) call.inputAligned (by decide)
    have shape : (wrapperEnter call.cpu).mem = wrapperSavedMemory call.cpu := mem
    apply sealed_args_data
    · rw [keeps 12#5 (by decide)]
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes, countAlign, beq_self_eq_true, Bool.true_and, shape]
      exact writeWords_canRead _ _ _ _ _ _ count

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

theorem read_sealed_native {base : Addr} (call : Invocation base) :
    Serial base call.cpu (observations entryCode call.cpu) (readSealed call.cpu) ∧
      SealedHeader call (readSealed call.cpu) := by
  have shape : runDecoded entryCode call.cpu = readSealed call.cpu := by
    rw [entryCode, run_append, run_core]
    rfl
  have run := wrapper_fragment_data frame_code_bound.1 call.pc call.wrapperCode call.aligned
    call.wrapperPlacement call.permissions call.ram (entry_grants call)
  exact ⟨shape ▸ run, read_sealed_effect call⟩

theorem Serial.keeps_wrapper {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)}
    (run : Serial base call.cpu events s) : Code base s :=
  run.keeps_code call.wrapperCode (fun i fits =>
    (allPerm_true_iff _ _ _ _).mp call.wrapperPlacement.executable i (by omega))

end Crypto.AES128GCMAD.RISCV64
