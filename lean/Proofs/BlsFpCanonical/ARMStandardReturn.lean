import Proofs.BlsFpCanonical.ARMStandardMultiply

namespace Crypto.BlsFpCanonical.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells restored_register restoreState return_code savedRegister
  writeWords_canRead writeWords_outside writeWords_word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (writeWords)

def released (s : State) : State := (s.writeReg64 .sp (s.sp + 48#64)).setPC (s.pc + 4#64)

theorem release_effect (s : State) :
    runDecoded [.addSubImm .W64 .ADD .sp .sp 48 false] s = released s := by
  simp [released, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.State.advancePC, addWithCarry64_add]

attribute [local irreducible] multiplied called

theorem released_stack {base : Word} {c : Invocation base}
    (childSP : (multiplied c.cpu).sp = locals c.cpu) :
    (released (multiplied c.cpu)).sp = c.cpu.sp - 96#64 := by
  change (multiplied c.cpu).sp + 48#64 = _
  rw [childSP]
  simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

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
  rw [childBase, writeWords_outside _ _ _ _ _ leafAway, ready.memory,
    writeWords_outside _ _ _ _ _ localAway]

theorem frame_saved {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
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
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (i : Fin 12) :
    (multiplied c.cpu).mem.canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [memory, Crypto.BlsFpNeg.ARM64.writeWords, Crypto.BlsFpMul.ARM64.frameMemory]
  apply writeWords_canRead
  apply writeWords_canRead
  apply ready.canRead
  rw [saved_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read _ _ c.stackValid c.readStack _ 8 (by change 80 + 8 * i.val + 8 ≤ 176; have := i.isLt; omega)

def finished (s : State) : State := runDecoded afterCall (multiplied s)

structure FrameRestored (initial mid final : State) : Prop where
  link : final.pc = initial.readReg64 .lr
  stack : final.sp = initial.sp
  memory : final.mem = mid.mem
  status : final.status = mid.status
  saves : ∀ i : Fin 12, final.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)

abbrev ReturnFrame {base : Word} (c : Invocation base) : Prop :=
  FrameRestored c.cpu (multiplied c.cpu) (finished c.cpu)

attribute [local irreducible] runDecoded

private theorem exit_effect (s : State) (aligned : (released s).spAligned = true)
    (readable : ∀ i : Fin 12, (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded afterCall s = restoreState (released s) 96#64 := by
  have split : afterCall = [.addSubImm .W64 .ADD .sp .sp 48 false] ++
      Crypto.HMACSHA256.ARM64.restoreCode 96#64 := rfl
  rw [split, Crypto.Poly1305.ARM64.run_append, release_effect, return_code _ _ aligned readable]

private theorem exit_mem (s : State) : (restoreState (released s) 96#64).mem = s.mem := rfl

private theorem exit_status (s : State) : (restoreState (released s) 96#64).status = s.status := rfl

theorem release_aligned (s : State) {stack : Word} (rest : (released s).sp = stack)
    (aligned : stack &&& 15#64 = 0#64) : (released s).spAligned = true := by
  unfold State.spAligned
  rw [rest, aligned]
  rfl

theorem release_readable (s : State) {stack : Word} (rest : (released s).sp = stack) (off : Word)
    (read : s.mem.canRead (stack + off) 8 = true) :
    (released s).mem.canRead ((released s).sp + off) 8 = true :=
  (congrArg (fun p => s.mem.canRead (p + off) 8) rest).trans read

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem finish_state {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (childSP : (multiplied c.cpu).sp = locals c.cpu) :
    finished c.cpu = restoreState (released (multiplied c.cpu)) 96#64 := by
  exact exit_effect (multiplied c.cpu) (release_aligned _ (released_stack childSP) c.savedAligned)
    (fun i => release_readable _ (released_stack childSP) _ (frame_readable ready output memory i))

private theorem restore_facts (initial mid final : State)
    (finish : final = restoreState (released mid) 96#64)
    (oldStack : (released mid).sp = initial.sp - 96#64)
    (saved : ∀ i : Fin 12,
      mid.mem.read64 (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = initial.readReg64 (savedRegister i.val)) :
    FrameRestored initial mid final := by
  let rest := released mid
  have slots (i : Fin 12) : rest.mem.read64 (rest.sp + BitVec.ofNat 64 (8 * i.val)) =
      initial.readReg64 (savedRegister i.val) := by
    rw [show rest.sp = initial.sp - 96#64 from oldStack]
    exact saved i
  have stack : rest.sp + 96#64 = initial.sp := by
    rw [show rest.sp = initial.sp - 96#64 from oldStack, BitVec.sub_add_cancel]
  exact ⟨(congrArg State.pc finish).trans (slots 1),
    (congrArg State.sp finish).trans stack, (congrArg State.mem finish).trans (exit_mem _),
    (congrArg State.status finish).trans (exit_status _),
    fun i => (congrArg (fun s => s.readReg64 (savedRegister i.val)) finish).trans
      ((restored_register rest 96#64 i).trans (slots i))⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem return_frame {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (childSP : (multiplied c.cpu).sp = locals c.cpu) : ReturnFrame c :=
  restore_facts c.cpu (multiplied c.cpu) (finished c.cpu) (finish_state ready output memory childSP)
    (released_stack childSP) (frame_saved ready output memory)

end Crypto.BlsFpCanonical.ARM64.StandardCall
