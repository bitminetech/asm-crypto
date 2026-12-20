import Proofs.BlsFp2NegLegacy.Frame
import Proofs.BlsFp2NegLegacy.X86Composition
import Proofs.BlsFp2MulNr.X86Entry

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace Crypto.BlsFp2NegLegacy.X86_64

open Crypto.Baseline (Region)
open Crypto.BlsFp2Add.ARM64 (fieldRegion readCoefficients)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (keepPointers remembered remember_effect lea_reg)
open Crypto.Poly1305.X86_64
  (execute_append enteredCaller entered_caller_state caller_enter_execution callerStack)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp2MulNr.X86_64 (input output temporary)

def enter := callerEnter 56#64 4 ++ keepPointers
def entered (s : Cpu) := execute enter s
def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 112#64, 112⟩
def savedArea (s : Cpu) : Region := slice (stack s) 64 48
def slot (s : Cpu) : Region := slice (stack s) 0 8
def outerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

structure Entry (s t : Cpu) : Prop where
  rsp : t.regs.get .rsp = temporary s
  pc : t.rip = s.rip + 20#64
  savedDst : t.regs.get .rbx = output s
  savedSrc : t.regs.get .rbp = input s
  mem : t.mem = pushedMemory s 6
  live : t.ms = none

theorem entry (s : Cpu) (live : s.ms = none) : Entry s (entered s) := by
  rw [entered, enter, execute_append, caller_enter_execution s _ _ live]
  let frame := enteredCaller s 56#64 4
  obtain ⟨state, pc, regs, mem⟩ := entered_caller_state s 56#64 4
  have wake : frame.ms = none := state.trans live
  rw [remember_effect _ wake]
  refine ⟨?_, ?_, ?_, ?_, mem, wake⟩ <;>
    simp (config := {decide := true}) [input, output, temporary, remembered, Regs.get_set_ne,
      frame, callerStack, BitVec.add_assoc, BitVec.sub_sub, pc, regs]

theorem saved_addr (s : Cpu) : (savedArea s).base = savedBase s := by
  simp [savedArea, stack, slice, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem entry_outside (s : Cpu) (live : s.ms = none) (validStack : (stack s).Valid)
    (p : Val) (away : ¬(stack s).Contains p) :
    (byteView (entered s).mem).cells p = (byteView s.mem).cells p := by
  rw [(entry s live).mem]
  have valid : (savedArea s).Valid := slice_valid _ 64 48 validStack (by change 64+48 ≤ 112; decide) (by decide)
  have outside : ¬(savedArea s).Contains p := fun h =>
    away (slice_inside _ 64 48 validStack (by change 64+48 ≤ 112; decide) (by decide) p h)
  have gap := caller_outside_delta _ valid p outside
  rw [saved_addr] at gap
  have bytes := frame_saved_outside .entry s p gap
  rw [frame_saved_memory] at bytes
  exact congrArg (fun value => some (none,value)) bytes

end Crypto.BlsFp2NegLegacy.X86_64
