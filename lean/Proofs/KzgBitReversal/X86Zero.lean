import Proofs.KzgBitReversal.X86Effects
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86BlockTail

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64

def saveAndAllocate : List Instr := entry.take 7

private theorem prologue_code : saveAndAllocate = saveCode .key := rfl
theorem epilogue_code : exit = clearStatus :: returnCode 8#64 4 := rfl

def cleared (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rax 0#64
    rip := s.rip + 2#64
    flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}}

theorem clear_effect (s : Cpu) (live : s.ms = none) : step clearStatus s = cleared s := by
  rw [clearStatus, step_xor_reg_reg _ _ _ live]
  simp [cleared, Value.trunc, Value.writeView, Size.mask]

theorem clear_status_rsp (s : Cpu) : (cleared s).regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [cleared, Regs.get_set_ne]

set_option maxRecDepth 8192 in
theorem save_outcome (s : Cpu) (live : s.ms = none) :
    execute saveAndAllocate s = enteredFrame .key s := by
  rw [prologue_code]
  unfold saveCode enteredFrame
  rw [execute_append]
  change step (allocate .key) (X86.run _ s) = _
  rw [run_save_registers _ _ live, allocate_frame]
  simpa [saveSlots, saveRegister] using live

theorem link_preserved (s : Cpu) :
    (enteredFrame .key s).mem.readSize .q (s.regs.get .rsp) =
      s.mem.readSize .q (s.regs.get .rsp) := by
  apply Mem.readN_congr _ _ _ 8
  intro i inside
  apply frame_saved_outside
  have distance : s.regs.get .rsp + BitVec.ofNat 64 i - savedBase s =
      BitVec.ofNat 64 (i + 48) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.add_comm (BitVec.ofNat 64 (i + 48)), BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 i)]
    change s.regs.get .rsp + BitVec.ofNat 64 i =
      (s.regs.get .rsp - 48#64) + (48#64 + BitVec.ofNat 64 i)
    rw [← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [distance, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Crypto.KzgBitReversal.X86_64
