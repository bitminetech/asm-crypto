import Proofs.Ed25519PublicKey.X86CallerPowerCopy

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_memory frame_saved_outside frame_saved_word
  return_run restored_live restored_register restored_stack_and_link)
open Crypto.ARM64.Imported (address_delta)

def PowerSavedCells (s out : Cpu) : Prop :=
  ∀ i : Fin 56, let p := savedBase s + BitVec.ofNat 64 i.val
    (byteView out.mem).cells p = (byteView (powerSaved s).mem).cells p

theorem powerSavedMem (s : Cpu) (live : s.ms = none) :
    (powerSaved s).mem = (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem := by
  rw [show powerSaved s = enteredCaller s 72#64 4 from caller_enter_execution s 72#64 4 live,
    (entered_caller_state s 72#64 4).2.2.2, frame_saved_memory]

theorem powerSavedWord {s out : Cpu} (frame : PowerSavedCells s out)
    (offset : Nat) (fits : offset + 8 ≤ 56) :
    out.mem.readSize .q (savedBase s + BitVec.ofNat 64 offset) =
      (powerSaved s).mem.readSize .q (savedBase s + BitVec.ofNat 64 offset) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame ⟨offset + j.val, by have := j.isLt; omega⟩

theorem powerSavedLink (s : Cpu) (live : s.ms = none) :
    (powerSaved s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [powerSavedMem s live, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  have away : 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - savedBase s).toNat := by
    have offset : s.regs.get .rsp = savedBase s + 48#64 := by rw [savedBase, BitVec.sub_add_cancel]
    have address : s.regs.get .rsp + BitVec.ofNat 64 j.val =
        savedBase s + BitVec.ofNat 64 (48 + j.val) := by
      rw [offset, BitVec.add_assoc, BitVec.ofNat_add]
    rw [address, address_delta,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  exact congrArg (fun b : BitVec 8 => some (none, b)) (frame_saved_outside .entry s _ away)

structure PowerNativeRestored (entry out : Cpu) : Prop where
  target : canonical (out.mem.readSize .q (out.regs.get .rsp + 72#64 + 48#64)) = true
  slot : out.regs.get .rsp + 72#64 = savedBase entry
  pc : (run powerRestore out).rip = entry.mem.readSize .q (entry.regs.get .rsp)
  rsp : (run powerRestore out).regs.get .rsp = entry.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, (run powerRestore out).regs.get (savedReg i) = entry.regs.get (savedReg i)
  live : (run powerRestore out).ms = none

set_option maxRecDepth 8192 in
theorem callerPower_nativeRestore {s out : Cpu} (live : s.ms = none) (active : out.ms = none)
    (stack : out.regs.get .rsp = callerStack s 72#64) (frame : PowerSavedCells s out)
    (canReturn : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    PowerNativeRestored s out := by
  have slot : out.regs.get .rsp + 72#64 = savedBase s := by
    rw [stack, callerStack, BitVec.sub_add_cancel]
    rfl
  have entryLink : savedBase s + 48#64 = s.regs.get .rsp := by rw [savedBase, BitVec.sub_add_cancel]
  have saved := powerSavedWord frame 48 (by decide)
  change out.mem.readSize .q (savedBase s + 48#64) =
    (powerSaved s).mem.readSize .q (savedBase s + 48#64) at saved
  have returnWord : out.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [entryLink] at saved
    exact saved.trans (powerSavedLink s live)
  have ret : canonical (out.mem.readSize .q (out.regs.get .rsp + 72#64 + 48#64)) = true := by
    rw [slot, entryLink, returnWord]
    exact canReturn
  have done := return_run out 72#64 4 active ret
  have pc : (run powerRestore out).rip = s.mem.readSize .q (s.regs.get .rsp) := by
    unfold powerRestore
    rw [done, (restored_stack_and_link _ _ _).2.1, slot, entryLink, returnWord]
  have rsp : (run powerRestore out).regs.get .rsp = s.regs.get .rsp + 8#64 := by
    unfold powerRestore
    rw [done, (restored_stack_and_link _ _ _).1, slot, show 56#64 = 48#64 + 8#64 from rfl,
      ← BitVec.add_assoc, entryLink]
  have regs (i : Fin 6) : (run powerRestore out).regs.get (savedReg i) = s.regs.get (savedReg i) := by
    unfold powerRestore
    rw [done, restored_register, slot]
    have word := powerSavedWord frame (savedOffset i) (by unfold savedOffset; have := i.isLt; omega)
    exact word.trans (by rw [powerSavedMem s live]; exact frame_saved_word .entry s i)
  exact ⟨ret, slot, pc, rsp, regs, (congrArg Cpu.ms done).trans ((restored_live out 72#64 4).trans active)⟩

end Crypto.Ed25519.PublicKey.X86_64
