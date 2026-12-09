import Proofs.BlsFpFromBytes.X86ADXStandardMultiply
import Proofs.BlsFpFromBytes.X86ADXStandardTail
import Proofs.X86_64.PlatformFrame

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardAccelerated
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta read8_of_cell)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory savedOffset frame_saved_word frame_saved_memory store64_outside
  return_run restoredState restored_stack_and_link restored_live restored_register)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X86_64 (byteView byteView_read savedReg)
open Crypto.BlsFpMul.X86_64.ADX (afterSave pushed_byte)
open Crypto.BlsFpCanonical.X86_64 (wideStack locals nestedEntry literal_relative)

private abbrev entryStack := Crypto.BlsFpCanonical.X86_64.stack
open Crypto.Kzg.FrCanonical.X86_64 (outside_offset)


private theorem frame_relative (s : Cpu) : savedBase s = (wideStack s).base + 120#64 := by
  simp only [savedBase, wideStack, entryStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem link_relative (s : Cpu) : nestedEntry s = (wideStack s).base + 56#64 := by
  simp only [nestedEntry, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem retained_stack_byte {base : Val} (c : Invocation base) (ready : CallReady c) (off : Nat) (upper : off < 56) :
    (multiplied c.cpu).mem.read (savedBase c.cpu + BitVec.ofNat 64 off) =
      (loaded c.cpu).mem.read (savedBase c.cpu + BitVec.ofNat 64 off) := by
  let p := savedBase c.cpu + BitVec.ofNat 64 off
  have pos : p = (wideStack c.cpu).base + BitVec.ofNat 64 (120 + off) := by
    dsimp only [p]
    rw [frame_relative, BitVec.ofNat_add, BitVec.add_assoc]
  have inStack : (wideStack c.cpu).Contains p := by
    rw [pos]
    exact caller_region_contains_offset _ c.stackValid _ (by change 120 + off < 176; omega)
  have noResult : ¬(outputRegion c.cpu).Contains p := fun result => c.stackOutput p ⟨inStack, result⟩
  have pastResult := caller_outside_delta _ c.outputValid p noResult
  have distance : (p - (wideStack c.cpu).base).toNat = 120 + off := by
    rw [pos, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 120 + off < 2 ^ 64)]
  have away : 120 + off ≤ (p - (wideStack c.cpu).base).toNat := by omega
  have pastInner : 56 ≤ (p - Crypto.BlsFpMul.X86_64.ADX.savedBase (called c.cpu)).toNat := by
    rw [ready.saved_base, distance]
    omega
  have pastLink : 8 ≤ (p - nestedEntry c.cpu).toNat := by
    rw [link_relative]
    exact outside_offset _ _ (120 + off) 56 8 (by omega) away
  have childMemory := ready.mul_result.memory
  rw [ready.destination] at childMemory
  have outCell : (byteView (multiplied c.cpu).mem).cells p = (byteView (afterSave (called c.cpu)).mem).cells p := by
    rw [childMemory]
    exact writeWords_outside _ _ _ _ _ pastResult
  have pushedCell := pushed_byte (called c.cpu) p pastInner
  have read : (multiplied c.cpu).mem.read p = (called c.cpu).mem.read p := by
    simpa only [byteView_read] using read8_of_cell p (outCell.trans pushedCell)
  exact read.trans (by
    rw [ready.memory, store64_outside _ _ _ _ pastLink])

private theorem retained_stack_word {base : Val} (c : Invocation base) (ready : CallReady c) (off : Nat) (inside : off + 8 ≤ 56) :
    (multiplied c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) =
      (loaded c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact retained_stack_byte c ready _ (by omega)


theorem CallReady.return_stack {base : Val} {c : Invocation base} (ready : CallReady c) :
    (multiplied c.cpu).regs.get .rsp = locals c.cpu := by
  rw [ready.mul_result.stack, ready.stack, ← literal_relative]

theorem CallReady.return_site {base : Val} {c : Invocation base} (ready : CallReady c) :
    (multiplied c.cpu).rip = continueAt base :=
  ready.mul_result.returns.trans ready.return_word

theorem CallReady.saved_value {base : Val} {c : Invocation base} (ready : CallReady c) (i : Fin 6) :
    (multiplied c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      c.cpu.regs.get (savedReg i) := by
  have original := frame_saved_word .key c.cpu i
  rw [frame_saved_memory] at original
  exact (retained_stack_word c ready _ (by unfold savedOffset; omega)).trans
    ((loaded_saved_word c _ (by unfold savedOffset; omega)).trans original)

theorem CallReady.link_value {base : Val} {c : Invocation base} (ready : CallReady c) :
    (multiplied c.cpu).mem.readSize .q (entryStack c.cpu) = c.cpu.mem.readSize .q (entryStack c.cpu) := by
  have atLink : savedBase c.cpu + 48#64 = entryStack c.cpu := BitVec.sub_add_cancel _ _
  have read := (retained_stack_word c ready 48 (by decide)).trans (loaded_saved_word c 48 (by decide))
  rw [show BitVec.ofNat 64 48 = 48#64 by rfl, atLink] at read
  exact read.trans (original_link c.cpu)

def finished (s : Cpu) : Cpu := execute (tail 0) (multiplied s)

structure ReturnFacts {base : Val} (c : Invocation base) : Prop where
  memory : (finished c.cpu).mem = (multiplied c.cpu).mem
  pc : (finished c.cpu).rip = c.cpu.mem.readSize .q (entryStack c.cpu)
  stack : (finished c.cpu).regs.get .rsp = entryStack c.cpu + 8#64
  live : (finished c.cpu).ms = none
  saved : ∀ i : Fin 6, (finished c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : (finished c.cpu).regs.get .rax = 0#64

attribute [local irreducible] multiplied

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem CallReady.return_facts {base : Val} {c : Invocation base} (ready : CallReady c) : ReturnFacts c := by
  have frame : locals c.cpu + 56#64 = savedBase c.cpu := by
    simp only [locals, entryStack, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have atLink : locals c.cpu + 104#64 = entryStack c.cpu := BitVec.sub_add_cancel _ _
  have target : canonical ((multiplied c.cpu).mem.readSize .q ((multiplied c.cpu).regs.get .rsp + 104#64)) = true := by
    rw [ready.return_stack, atLink, ready.link_value]
    exact c.returnCanonical
  have returned : Returned (multiplied c.cpu) (finished c.cpu) 0 := tail_effect _ _ (by decide) ready.mul_result.live target
  refine ⟨returned.memory, ?_, ?_, returned.live, ?_, returned.result⟩
  · rw [returned.pc, ready.return_stack, atLink, ready.link_value]
  · rw [returned.stack, ready.return_stack, locals]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  · intro i
    rw [returned.saved, ready.return_stack, frame]
    exact ready.saved_value i

end Crypto.BlsFpFromBytes.StandardADXX86_64
