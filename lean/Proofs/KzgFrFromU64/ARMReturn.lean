import Proofs.KzgFrFromU64.ARMMultiply

namespace Crypto.Kzg.FrFromU64.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells restored_register restoreState return_code savedRegister
  writeWords writeWords_canRead writeWords_outside writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open EthLib.Base.ByteOrder (toLE)

def released (s : State) : State := (s.writeReg64 .sp (s.sp + 32#64)).setPC (s.pc + 4#64)

theorem release_effect (s : State) :
    runDecoded [.addSubImm .W64 .ADD .sp .sp 32 false] s = released s := by
  simp [released, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.State.advancePC, addWithCarry64_add]

theorem multiplied_stack {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} {c : Invocation base nativeScope} (ready : CallReady c) :
    (multiplied c.cpu).sp = locals c.cpu :=
  (Crypto.Kzg.FrMul.ARM64.stack_preserved _).trans ready.stack

attribute [local irreducible] multiplied called

theorem released_stack {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} {c : Invocation base nativeScope} (ready : CallReady c) :
    (released (multiplied c.cpu)).sp = c.cpu.sp - 96#64 := by
  change (multiplied c.cpu).sp + 32#64 = _
  rw [multiplied_stack ready]
  simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem saved_address (s : State) : s.sp - 96#64 = locals s + 32#64 := by
  simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem stack_byte {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} {c : Invocation base nativeScope} (ready : CallReady c) (output : Words)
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

theorem frame_saved {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} {c : Invocation base nativeScope} (ready : CallReady c) (output : Words)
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

theorem frame_readable {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} {c : Invocation base nativeScope} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output)
    (i : Fin 12) :
    (multiplied c.cpu).mem.canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [memory, writeLimbs]
  apply writeWords_canRead
  apply ready.canRead
  rw [saved_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read _ _ c.stackValid c.readStack _ 8 (by change 32 + 8 * i.val + 8 ≤ 128; have := i.isLt; omega)

def finished (s : State) : State := runDecoded afterCall (multiplied s)

structure ReturnFrame {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : Prop where
  link : (finished c.cpu).pc = c.cpu.readReg64 .lr
  stack : (finished c.cpu).sp = c.cpu.sp
  memory : (finished c.cpu).mem = (multiplied c.cpu).mem
  status : (finished c.cpu).status = (multiplied c.cpu).status
  saves : ∀ i : Fin 12, (finished c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)

attribute [local irreducible] runDecoded

private theorem exit_effect (s : State) (aligned : (released s).spAligned = true)
    (readable : ∀ i : Fin 12, (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded afterCall s = restoreState (released s) 96#64 := by
  have split : afterCall = [.addSubImm .W64 .ADD .sp .sp 32 false] ++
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
theorem finish_state {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} {c : Invocation base nativeScope} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output) :
    finished c.cpu = restoreState (released (multiplied c.cpu)) 96#64 := by
  exact exit_effect (multiplied c.cpu) (release_aligned _ (released_stack ready) c.savedAligned)
    (fun i => release_readable _ (released_stack ready) _ (frame_readable ready output memory i))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem return_frame {base : Word} {nativeScope : State → Crypto.Baseline.BorrowScope} {c : Invocation base nativeScope} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output) :
    ReturnFrame c := by
  let rest := released (multiplied c.cpu)
  have saved (i : Fin 12) : rest.mem.read64 (rest.sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    rw [show rest.sp = c.cpu.sp - 96#64 from released_stack ready]
    exact frame_saved ready output memory i
  have finish : finished c.cpu = restoreState rest 96#64 := finish_state ready output memory
  have stack : rest.sp + 96#64 = c.cpu.sp := by
    rw [show rest.sp = c.cpu.sp - 96#64 from released_stack ready, BitVec.sub_add_cancel]
  exact ⟨(congrArg State.pc finish).trans (saved 1),
    (congrArg State.sp finish).trans stack, (congrArg State.mem finish).trans (exit_mem _),
    (congrArg State.status finish).trans (exit_status _),
    fun i => (congrArg (fun s => s.readReg64 (savedRegister i.val)) finish).trans
      ((restored_register rest 96#64 i).trans (saved i))⟩

end Crypto.Kzg.FrFromU64.ARM64
