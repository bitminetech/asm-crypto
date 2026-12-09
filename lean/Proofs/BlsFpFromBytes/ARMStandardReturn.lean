import Proofs.BlsFpFromBytes.ARMStandardMultiply
import Proofs.BlsFpFromBytes.ARMStandardTail

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells restored_register restoreState return_code savedRegister
  writeWords writeWords_canRead writeWords_outside writeWords_word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpCanonical.ARM64 (locals)
open EthLib.Base.ByteOrder (toLE)

attribute [local irreducible] multiplied called

private theorem stack_byte {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (off : Nat) (above : 80 ≤ off) (below : off < 176) :
    (multiplied c.cpu).mem.cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) =
      (frameMem c.cpu 96#64).cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) := by
  let address := (stackRegion c.cpu).base + BitVec.ofNat 64 off
  have within : (stackRegion c.cpu).Contains address := caller_region_contains_offset _ c.stackValid off below
  have apart : ¬(outputRegion c.cpu).Contains address := fun there => c.stackOutput _ ⟨within, there⟩
  have leafAway : 32 ≤ (address - (leafFrame c.cpu).base).toNat := by
    have start : (leafFrame c.cpu).base = (stackRegion c.cpu).base := by simp [leafFrame, Crypto.BlsFp12Conjugate.slice]
    rw [start, show address = (stackRegion c.cpu).base + BitVec.ofNat 64 off from rfl, address_delta,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
    omega
  have localAway : 48 ≤ (address - locals c.cpu).toNat := by
    rw [local_address, show address = (stackRegion c.cpu).base + BitVec.ofNat 64 off from rfl,
      bv_add_sub_add_left]
    change 48 ≤ (BitVec.ofNat 64 off - 32#64).toNat
    rw [BitVec.toNat_sub]
    have small : off < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [memory, Crypto.BlsFpNeg.ARM64.writeWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid _ apart)]
  have childBase : (called c.cpu).sp - 32#64 = (leafFrame c.cpu).base := child_stack ready
  unfold Crypto.BlsFpMul.ARM64.frameMemory
  rw [childBase, writeWords_outside _ _ _ _ _ leafAway, ready.memory, Crypto.BlsFpNeg.ARM64.writeWords,
    writeWords_outside _ _ _ _ _ localAway]

private theorem frame_saved_from (s : State) (mem : Arm64.Memory)
    (cells : ∀ off, 80 ≤ off → off < 176 →
      mem.cells ((stackRegion s).base + BitVec.ofNat 64 off) =
        (frameMem s 96#64).cells ((stackRegion s).base + BitVec.ofNat 64 off))
    (i : Fin 12) :
    mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)
  have agrees : mem.read64 p = (frameMem s 96#64).read64 p := by
    apply read64_eq_of_cells
    intro j
    unfold p
    rw [saved_address, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (by omega) (by have := i.isLt; have := j.isLt; omega)
  exact agrees.trans (writeWords_word s.mem (s.sp - 96#64)
    (fun j => s.readReg64 (savedRegister j)) 12 i.val i.isLt (by decide))

theorem frame_saved {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (i : Fin 12) :
    (multiplied c.cpu).mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) :=
  frame_saved_from c.cpu (multiplied c.cpu).mem (stack_byte ready output memory) i

private theorem output_can_read (current calleeMem : Arm64.Memory) (childFrame output : Word)
    (spill : Nat → Word) (words : Words)
    (written : current = writeWords (Crypto.HMACSHA256.ARM64.writeWords calleeMem childFrame spill 4) output words)
    (p : Word) (width : Nat) (grant : calleeMem.canRead p width = true) :
    current.canRead p width = true := by
  rw [written, Crypto.BlsFpNeg.ARM64.writeWords]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ grant)

theorem frame_readable {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (i : Fin 12) :
    (multiplied c.cpu).mem.canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  apply output_can_read _ (called c.cpu).mem _ _ _ output memory
  apply ready.canRead
  rw [saved_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read _ _ c.stackValid c.readStack _ 8 (by change 80 + 8 * i.val + 8 ≤ 176; have := i.isLt; omega)

def finished (s : State) : State := runDecoded (tail 0) (multiplied s)

structure ReturnFrame {base : Word} (c : Invocation base) : Prop where
  link : (finished c.cpu).pc = c.cpu.readReg64 .lr
  stack : (finished c.cpu).sp = c.cpu.sp
  memory : (finished c.cpu).mem = (multiplied c.cpu).mem
  status : (finished c.cpu).status = (multiplied c.cpu).status
  saves : ∀ i : Fin 12, (finished c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  success : (finished c.cpu).readReg64 .x0 = 0#64

private theorem return_from (incoming s : State)
    (stack : s.sp = locals incoming)
    (aligned : (incoming.sp - 96#64) &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, s.mem.canRead (incoming.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (saved : ∀ i : Fin 12,
      s.mem.read64 (incoming.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = incoming.readReg64 (savedRegister i.val)) :
    let result := runDecoded (tail 0) s
    result.pc = incoming.readReg64 .lr ∧ result.sp = incoming.sp ∧ result.mem = s.mem ∧
      result.status = s.status ∧
      (∀ i : Fin 12, result.readReg64 (savedRegister i.val) = incoming.readReg64 (savedRegister i.val)) ∧
      result.readReg64 .x0 = 0#64 := by
  have frame : s.sp + 48#64 = incoming.sp - 96#64 := by
    rw [stack, local_address, BitVec.add_assoc, saved_address]
    rfl
  have align : (s.sp + 48#64) &&& 15#64 = 0#64 := by rwa [frame]
  have read (i : Fin 12) : s.mem.canRead (s.sp + 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frame]
    exact readable i
  have restored := tail_effect s 0 align read
  refine ⟨?_, ?_, restored.memory, restored.status, ?_, restored.output⟩
  · rw [restored.pc, show s.sp + 56#64 = s.sp + 48#64 + 8#64 by rw [BitVec.add_assoc]; rfl, frame]
    exact saved 1
  · rw [restored.stack, stack]
    change incoming.sp - 144#64 + 144#64 = incoming.sp
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [restored.saves, frame]
    exact saved i

theorem return_frame {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (childSP : (multiplied c.cpu).sp = locals c.cpu) :
    ReturnFrame c := by
  obtain ⟨pc, sp, contents, live, registers, status⟩ := return_from c.cpu (multiplied c.cpu)
    childSP c.savedAligned (frame_readable ready output memory) (frame_saved ready output memory)
  exact ⟨pc, sp, contents, live, registers, status⟩

end Crypto.BlsFpFromBytes.StandardARM64
