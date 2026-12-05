import Proofs.KzgFrFromU64.X86Multiply
import Proofs.X86_64.PlatformFrame

namespace Crypto.Kzg.FrFromU64.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta read8_of_cell)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory savedOffset frame_saved_word frame_saved_memory store64_outside
  return_run restoredState restored_stack_and_link restored_live restored_register)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X86_64 (byteView byteView_read savedReg)
open Crypto.Kzg.FrMul.X86_64 (pushed pushed_byte outputWord)

private theorem frame_relative (s : Cpu) : savedBase s = (wideStack s).base + 88#64 := by
  simp only [savedBase, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem link_relative (s : Cpu) : nestedEntry s = (wideStack s).base + 40#64 := by
  simp only [nestedEntry, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem locals_relative (s : Cpu) : locals s = (wideStack s).base + 48#64 := by
  rw [literal_relative, link_relative, BitVec.add_assoc]
  rfl

private theorem retained_stack_byte {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (off : Nat) (upper : off < 56) :
    (multiplied c.cpu).mem.read (savedBase c.cpu + BitVec.ofNat 64 off) =
      (pushedMemory c.cpu 6).read (savedBase c.cpu + BitVec.ofNat 64 off) := by
  let p := savedBase c.cpu + BitVec.ofNat 64 off
  have pos : p = (wideStack c.cpu).base + BitVec.ofNat 64 (88 + off) := by
    dsimp only [p]
    rw [frame_relative, BitVec.ofNat_add, BitVec.add_assoc]
  have inStack : (wideStack c.cpu).Contains p := by
    rw [pos]
    exact caller_region_contains_offset _ c.stackValid _ (by change 88 + off < 144; omega)
  have noResult : ¬(outputRegion c.cpu).Contains p := fun result => c.stackOutput p ⟨inStack, result⟩
  have pastResult := caller_outside_delta _ c.outputValid p noResult
  have distance : (p - (wideStack c.cpu).base).toNat = 88 + off := by
    rw [pos, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 88 + off < 2 ^ 64)]
  have away : 88 + off ≤ (p - (wideStack c.cpu).base).toNat := by omega
  have pastInner : 40 ≤ (p - Crypto.Kzg.FrMul.X86_64.savedBase (called c.cpu)).toNat := by
    rw [c.ready.saved_base, distance]
    omega
  have pastLink : 8 ≤ (p - nestedEntry c.cpu).toNat := by
    rw [link_relative]
    exact outside_offset _ _ (88 + off) 40 8 (by omega) away
  have pastLiteral : 32 ≤ (p - locals c.cpu).toNat := by
    rw [locals_relative]
    exact outside_offset _ _ (88 + off) 48 32 (by omega) away
  have childMemory := c.mul_result.memory
  rw [c.ready.destination] at childMemory
  have outCell : (byteView (multiplied c.cpu).mem).cells p = (byteView (pushed (called c.cpu)).mem).cells p := by
    rw [childMemory]
    exact writeWords_outside _ _ _ _ _ pastResult
  have pushedCell := pushed_byte (called c.cpu) p pastInner
  have read : (multiplied c.cpu).mem.read p = (called c.cpu).mem.read p := by
    simpa only [byteView_read] using read8_of_cell p (outCell.trans pushedCell)
  exact read.trans (by
    rw [c.ready.memory, store64_outside _ _ _ _ pastLink, literal_outside _ _ _ _ pastLiteral])

private theorem retained_stack_word {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (off : Nat) (inside : off + 8 ≤ 56) :
    (multiplied c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) =
      (pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact retained_stack_byte c _ (by omega)

theorem Invocation.return_stack {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (multiplied c.cpu).regs.get .rsp = locals c.cpu := by
  rw [c.mul_result.stack, c.ready.stack, ← literal_relative]

theorem Invocation.return_site {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (multiplied c.cpu).rip = continueAt base :=
  c.mul_result.returns.trans c.ready.return_word

theorem Invocation.link_value {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (multiplied c.cpu).mem.readSize .q (stack c.cpu) = c.cpu.mem.readSize .q (stack c.cpu) := by
  have atLink : savedBase c.cpu + 48#64 = stack c.cpu := BitVec.sub_add_cancel _ _
  have read := retained_stack_word c 48 (by decide)
  rw [show BitVec.ofNat 64 48 = 48#64 by rfl, atLink] at read
  have original : (pushedMemory c.cpu 6).readSize .q (stack c.cpu) = c.cpu.mem.readSize .q (stack c.cpu) := by
    apply Mem.readN_congr _ _ _ 8
    intro i fits
    have place : stack c.cpu + BitVec.ofNat 64 i = savedBase c.cpu + BitVec.ofNat 64 (48 + i) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, atLink]
    have later : 48 ≤ (stack c.cpu + BitVec.ofNat 64 i - savedBase c.cpu).toNat := by
      rw [place, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + i < 2 ^ 64)]
      omega
    have outside := Crypto.HMACSHA256.X86_64.frame_saved_outside .key c.cpu _ later
    rw [frame_saved_memory] at outside
    exact outside
  exact read.trans original

theorem Invocation.saved_value {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (i : Fin 6) :
    (multiplied c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      c.cpu.regs.get (savedReg i) := by
  have original := frame_saved_word .key c.cpu i
  rw [frame_saved_memory] at original
  exact (retained_stack_word c _ (by unfold savedOffset; omega)).trans original

def finished (s : Cpu) := execute afterCall (multiplied s)

structure ReturnFacts {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : Prop where
  memory : (finished c.cpu).mem = (multiplied c.cpu).mem
  pc : (finished c.cpu).rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : (finished c.cpu).regs.get .rsp = stack c.cpu + 8#64
  live : (finished c.cpu).ms = none
  saved : ∀ i : Fin 6, (finished c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)

private theorem finish_shape {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope)
    (link : canonical ((multiplied c.cpu).mem.readSize .q
      ((multiplied c.cpu).regs.get .rsp + 40#64 + 48#64)) = true) :
    finished c.cpu = restoredState (multiplied c.cpu) 40#64 4 :=
  return_run _ _ _ c.mul_result.live link

attribute [local irreducible] multiplied finished

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem Invocation.return_facts {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : ReturnFacts c := by
  have saves : (multiplied c.cpu).regs.get .rsp + 40#64 = savedBase c.cpu := by
    rw [c.return_stack, locals, stack, savedBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have link : (multiplied c.cpu).regs.get .rsp + 40#64 + 48#64 = stack c.cpu := by
    rw [saves]
    exact BitVec.sub_add_cancel _ _
  have canonicalLink : canonical ((multiplied c.cpu).mem.readSize .q ((multiplied c.cpu).regs.get .rsp + 40#64 + 48#64)) = true := by
    rw [link, c.link_value]
    exact c.returnCanonical
  have shape : finished c.cpu = restoredState (multiplied c.cpu) 40#64 4 :=
    finish_shape c canonicalLink
  obtain ⟨sp, ip, mem⟩ := restored_stack_and_link (multiplied c.cpu) 40#64 4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [shape]
  · exact mem
  · rw [ip, link]
    exact c.link_value
  · rw [sp, show (multiplied c.cpu).regs.get .rsp + 40#64 + 56#64 = ((multiplied c.cpu).regs.get .rsp + 40#64 + 48#64) + 8#64 by
      simp only [BitVec.add_assoc]; rfl, link]
  · exact (restored_live _ _ _).trans c.mul_result.live
  · intro i
    rw [restored_register, saves]
    exact c.saved_value i

end Crypto.Kzg.FrFromU64.X86_64
