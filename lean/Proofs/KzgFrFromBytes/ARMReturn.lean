import Proofs.KzgFrFromBytes.ARMMultiply
import Proofs.KzgFrFromBytes.ARMTail

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells restored_register restoreState return_code savedRegister
  writeWords writeWords_canRead writeWords_outside writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.Kzg.FrFromDigest.ARM64 (locals)
open EthLib.Base.ByteOrder (toLE)

theorem multiplied_stack {base : Word} {c : Invocation base} (ready : CallReady c) :
    (multiplied c.cpu).sp = locals c.cpu :=
  (Crypto.Kzg.FrMul.ARM64.stack_preserved _).trans ready.stack

attribute [local irreducible] multiplied called

private theorem saved_address (s : State) : s.sp - 96#64 = locals s + 32#64 := by
  simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem stack_byte {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output)
    (off : Nat) (above : 32 ≤ off) (below : off < 128) :
    (multiplied c.cpu).mem.cells (locals c.cpu + BitVec.ofNat 64 off) =
      (frameMem c.cpu 96#64).cells (locals c.cpu + BitVec.ofNat 64 off) := by
  have within : (stackRegion c.cpu).Contains (locals c.cpu + BitVec.ofNat 64 off) :=
    caller_region_contains_offset _ c.stackValid off below
  have apart : ¬(outputRegion c.cpu).Contains (locals c.cpu + BitVec.ofNat 64 off) :=
    fun there => c.stackOutput _ ⟨within, there⟩
  have offset : 32 ≤ ((locals c.cpu + BitVec.ofNat 64 off) - locals c.cpu).toNat := by
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
    exact above
  rw [memory, writeLimbs, writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid _ apart),
    ready.memory, writeWords_outside _ _ _ _ _ offset]

theorem frame_saved {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output)
    (i : Fin 12) :
    (multiplied c.cpu).mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)
  have agrees : (multiplied c.cpu).mem.read64 p = (frameMem c.cpu 96#64).read64 p := by
    apply read64_eq_of_cells
    intro j
    unfold p
    rw [saved_address, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_byte ready output memory _ (by omega) (by have := i.isLt; have := j.isLt; omega)
  exact agrees.trans (writeWords_word c.cpu.mem (c.cpu.sp - 96#64)
    (fun j => c.cpu.readReg64 (savedRegister j)) 12 i.val i.isLt (by decide))

theorem frame_readable {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output)
    (i : Fin 12) :
    (multiplied c.cpu).mem.canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [memory, writeLimbs]
  apply writeWords_canRead
  apply ready.canRead
  rw [saved_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read _ _ c.stackValid c.readStack _ 8 (by change 32 + 8 * i.val + 8 ≤ 128; have := i.isLt; omega)


def finished (s : State) : State := runDecoded (tail 0) (multiplied s)

structure ReturnFrame {base : Word} (c : Invocation base) : Prop where
  link : (finished c.cpu).pc = c.cpu.readReg64 .lr
  stack : (finished c.cpu).sp = c.cpu.sp
  memory : (finished c.cpu).mem = (multiplied c.cpu).mem
  status : (finished c.cpu).status = (multiplied c.cpu).status
  saves : ∀ i : Fin 12, (finished c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  success : (finished c.cpu).readReg64 .x0 = 0#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem return_frame {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output) :
    ReturnFrame c := by
  let s := multiplied c.cpu
  have stack : s.sp = locals c.cpu := multiplied_stack ready
  have frame : s.sp + 32#64 = c.cpu.sp - 96#64 := by rw [stack, saved_address]
  have align : (s.sp + 32#64) &&& 15#64 = 0#64 := by rw [frame]; exact c.savedAligned
  have read (i : Fin 12) : s.mem.canRead (s.sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frame]
    exact frame_readable ready output memory i
  have restored : Returned s (finished c.cpu) 0 := tail_effect s 0 align read
  refine ⟨?_, ?_, restored.memory, restored.status, ?_, restored.output⟩
  · rw [restored.pc, show s.sp + 40#64 = s.sp + 32#64 + 8#64 by rw [BitVec.add_assoc]; rfl, frame]
    exact frame_saved ready output memory 1
  · rw [restored.stack, stack]
    change c.cpu.sp - 128#64 + 128#64 = c.cpu.sp
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [restored.saves, frame]
    exact frame_saved ready output memory i

end Crypto.Kzg.FrFromBytes.ARM64
