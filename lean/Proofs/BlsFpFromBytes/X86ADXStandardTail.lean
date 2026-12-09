import Proofs.BlsFpFromBytes.X86ADXStandardChoice
import Proofs.HMACSHA256.X86Return

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardAccelerated
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append immediate immediate_effect)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_word frame_saved_memory frame_saved_outside
  returnCode return_run restoredState restored_stack_and_link restored_live restored_register restored_status)
open Crypto.BlsFpCanonical.X86_64 (wideStack stack locals)
open Crypto.ARM64.Imported (address_delta)
open Crypto.X86_64 (savedReg)

def reported (s : Cpu) (status : Val) : Cpu :=
  {s with regs := s.regs.set .rax status, rip := s.rip + 5#64}

structure Returned (s out : Cpu) (status : Val) : Prop where
  result : out.regs.get .rax = status
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp + 104#64)
  stack : out.regs.get .rsp = s.regs.get .rsp + 112#64
  live : out.ms = none
  memory : out.mem = s.mem
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) =
    s.mem.readSize .q (s.regs.get .rsp + 56#64 + BitVec.ofNat 64 (savedOffset i))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem tail_effect (s : Cpu) (status : Val) (fit : Value.trunc .d status = status) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64)) = true) :
    Returned s (execute (tail status) s) status := by
  let u := reported s status
  have sp : u.regs.get .rsp = s.regs.get .rsp := Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)
  have link : canonical (u.mem.readSize .q (u.regs.get .rsp + 56#64 + 48#64)) = true := by
    rw [sp, BitVec.add_assoc]
    exact target
  have changeStatus : execute [immediate .rax status] s = u := immediate_effect s _ _ fit live
  have split : tail status = [immediate .rax status] ++ returnCode 56 4 := rfl
  have ret : execute (returnCode 56 4) u = restoredState u 56#64 4 := return_run _ _ _ live link
  rw [split, execute_append, changeStatus, ret]
  have effects := restored_stack_and_link u 56#64 4
  constructor
  · rw [restored_status]
    change (s.regs.set .rax status).get .rax = status
    exact Regs.get_set_same _ _ _
  · rw [effects.2.1, sp, BitVec.add_assoc]; rfl
  · rw [effects.1, sp, BitVec.add_assoc]; rfl
  · exact (restored_live _ _ _).trans live
  · exact effects.2.2
  · intro i
    rw [restored_register, sp]
    rfl

private theorem locals_saved (s : Cpu) : locals s + 56#64 = savedBase s := by
  simp only [locals, stack, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

theorem loaded_saved_word {base : Val} (c : Invocation base) (off : Nat) (inside : off < 56) :
    (loaded c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) =
      (pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro i fits
  have p : savedBase c.cpu + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
      locals c.cpu + BitVec.ofNat 64 (56 + off + i) := by
    rw [← locals_saved, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  rw [loaded_memory _ c.savedInputFrame]
  apply literal_outside
  rw [p, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 56 + off + i < 2 ^ 64)]
  omega

theorem original_link (s : Cpu) :
    (pushedMemory s 6).readSize .q (stack s) = s.mem.readSize .q (stack s) := by
  apply Mem.readN_congr _ _ _ 8
  intro i fits
  have atLink : savedBase s + 48#64 = stack s := BitVec.sub_add_cancel _ _
  have place : stack s + BitVec.ofNat 64 i = savedBase s + BitVec.ofNat 64 (48 + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, atLink]
  have later : 48 ≤ (stack s + BitVec.ofNat 64 i - savedBase s).toNat := by
    rw [place, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + i < 2 ^ 64)]
    omega
  have outside := frame_saved_outside .key s _ later
  rw [frame_saved_memory] at outside
  exact outside

def rejection (s : Cpu) : Cpu := execute (tail 10) (decided s)

structure Rejection {base : Val} (c : Invocation base) : Prop where
  result : (rejection c.cpu).regs.get .rax = 10#64
  pc : (rejection c.cpu).rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : (rejection c.cpu).regs.get .rsp = stack c.cpu + 8#64
  live : (rejection c.cpu).ms = none
  saved : ∀ i : Fin 6, (rejection c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  memory : (rejection c.cpu).mem = (loaded c.cpu).mem

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
theorem reject_effect {base : Val} (c : Invocation base) : Rejection c := by
  have stack' : (decided c.cpu).regs.get .rsp = locals c.cpu :=
    (decision_reg c .rsp (by decide)).trans (loaded_stack c.cpu)
  have link : (decided c.cpu).mem.readSize .q ((decided c.cpu).regs.get .rsp + 104#64) =
      c.cpu.mem.readSize .q (stack c.cpu) := by
    have atLink : savedBase c.cpu + 48#64 = stack c.cpu := BitVec.sub_add_cancel _ _
    have address : locals c.cpu + 104#64 = stack c.cpu := by
      rw [← atLink, ← locals_saved, BitVec.add_assoc]; rfl
    have read := loaded_saved_word c 48 (by decide)
    rw [show BitVec.ofNat 64 48 = 48#64 from rfl, atLink] at read
    rw [decision_memory c, stack', address, read, original_link]
  have returned : Returned (decided c.cpu) (rejection c.cpu) 10#64 :=
    tail_effect _ _ (by decide) (decision_live c) (by rw [link]; exact c.returnCanonical)
  refine ⟨returned.result, returned.pc.trans link, ?_, returned.live, ?_, returned.memory.trans (decision_memory c)⟩
  · rw [returned.stack, stack', locals]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  · intro i
    rw [returned.saved, stack', locals_saved, decision_memory c,
      loaded_saved_word c _ (by unfold savedOffset; omega)]
    have word := frame_saved_word .key c.cpu i
    rw [frame_saved_memory] at word
    exact word

theorem reject_no_output_write {base : Val} (c : Invocation base) (p : Val)
    (inside : (outputRegion c.cpu).Contains p) :
    (rejection c.cpu).mem.read p = c.cpu.mem.read p := by
  rw [(reject_effect c).memory]
  exact loaded_outside c p (fun hit => c.stackOutput p ⟨hit, inside⟩)

end Crypto.BlsFpFromBytes.StandardADXX86_64
