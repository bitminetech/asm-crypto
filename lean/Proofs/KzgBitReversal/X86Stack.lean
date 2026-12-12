import Proofs.KzgBitReversal.X86Zero
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64
open Crypto.X86_64 (savedReg)

def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 56#64, 64⟩

theorem savedBase_address (s : Cpu) : savedBase s = (stackRegion s).base + 8#64 := by
  unfold savedBase stackRegion
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem link_address (s : Cpu) : s.regs.get .rsp = (stackRegion s).base + 56#64 :=
  (BitVec.sub_add_cancel _ _).symm

theorem saved_byte_in_stack (s : Cpu) (valid : (stackRegion s).Valid)
    (i : Fin 6) (j : Nat) (inside : j < 8) :
    (stackRegion s).Contains (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j) := by
  rw [savedBase_address, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  change (stackRegion s).Contains ((stackRegion s).base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (savedOffset i + j)))
  rw [← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := i.isLt; dsimp [savedOffset, stackRegion]; omega)

theorem link_byte_in_stack (s : Cpu) (valid : (stackRegion s).Valid) (j : Nat) (inside : j < 8) :
    (stackRegion s).Contains (s.regs.get .rsp + BitVec.ofNat 64 j) := by
  rw [link_address, BitVec.add_assoc]
  change (stackRegion s).Contains ((stackRegion s).base + (BitVec.ofNat 64 56 + _))
  rw [← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change 56 + j < 64; omega)

theorem prologue_outside (s : Cpu) (valid : (stackRegion s).Valid) (p : Val)
    (outside : ¬(stackRegion s).Contains p) :
    (enteredFrame .key s).mem.read p = s.mem.read p := by
  apply frame_saved_outside
  by_contra near
  let delta := (p - savedBase s).toNat
  have inside : delta < 48 := Nat.lt_of_not_ge near
  apply outside
  have pEq : p = savedBase s + BitVec.ofNat 64 delta :=
    (address_reconstruct (savedBase s) p).symm
  rw [pEq, savedBase_address, BitVec.add_assoc]
  change (stackRegion s).Contains ((stackRegion s).base + (BitVec.ofNat 64 8 + _))
  rw [← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change 8 + delta < 64; omega)

structure Restored (s out : Cpu) : Prop where
  status : out.regs.get .rax = 0
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem restored_stack (s body : Cpu) (live : body.ms = none)
    (valid : (stackRegion s).Valid) (rsp : body.regs.get .rsp = (stackRegion s).base)
    (held : ∀ p, (stackRegion s).Contains p → body.mem.read p = (enteredFrame .key s).mem.read p)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    Restored s (Crypto.ChaCha20.X86_64.execute exit body) ∧
      (Crypto.ChaCha20.X86_64.execute exit body).mem = body.mem := by
  have span : body.regs.get .rsp + 8#64 + 48#64 = s.regs.get .rsp := by
    rw [rsp, BitVec.add_assoc]
    exact (link_address s).symm
  have link : body.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [← link_preserved]
    apply Mem.readN_congr _ _ _ 8
    intro j inside
    exact held _ (link_byte_in_stack s valid j inside)
  have legal : canonical (body.mem.readSize .q (body.regs.get .rsp + 8#64 + 48#64)) = true := by
    rwa [span, link]
  rw [epilogue_code]
  change (_ ∧ (Crypto.ChaCha20.X86_64.execute (returnCode 8#64 4) (step clearStatus body)).mem = _)
  have stepEq : step clearStatus body = cleared body := clear_effect body live
  rw [show Crypto.ChaCha20.X86_64.execute (clearStatus :: returnCode 8#64 4) body =
    Crypto.ChaCha20.X86_64.execute (returnCode 8#64 4) (step clearStatus body) from rfl, stepEq]
  have result : Crypto.ChaCha20.X86_64.execute (returnCode 8#64 4) (cleared body) =
      restoredState (cleared body) 8#64 4 := return_run (cleared body) 8#64 4 live
        (by rw [clear_status_rsp]; exact legal)
  rw [result]
  obtain ⟨stack, ret, memory⟩ := restored_stack_and_link (cleared body) 8#64 4
  refine ⟨⟨?_, ?_, ?_, (restored_live _ _ _).trans live, ?_⟩, memory⟩
  · rw [restored_status]
    simp [cleared, Regs.get_set_same]
  · rw [ret, clear_status_rsp, span]
    exact link
  · rw [stack, clear_status_rsp, rsp, BitVec.add_assoc]
    change (stackRegion s).base + 64#64 = s.regs.get .rsp + 8#64
    rw [link_address s, BitVec.add_assoc]
    rfl
  · intro i
    rw [restored_register, clear_status_rsp, rsp, ← savedBase_address]
    change body.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _
    rw [← frame_saved_word .key s i]
    apply Mem.readN_congr _ _ _ 8
    intro j inside
    exact held _ (saved_byte_in_stack s valid i j inside)

end Crypto.KzgBitReversal.X86_64
