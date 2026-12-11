import Proofs.KzgFrFromBytes.ARMTail
import Proofs.KzgFrFromU64.ARMMultiply

namespace Crypto.Kzg.FrFromU64.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells restored_register restoreState return_code savedRegister
  writeWords writeWords_canRead writeWords_outside writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open EthLib.Base.ByteOrder (toLE)

def reported (s : State) : State := (s.writeReg64 .x0 0).setPC (s.pc + 4#64)

theorem report_effect (s : State) : runDecoded [zeroStatus] s = reported s :=
  Crypto.Kzg.FrFromBytes.ARM64.status_effect s 0

def released (s : State) : State := (s.writeReg64 .sp (s.sp + 32#64)).setPC (s.pc + 4#64)

theorem release_effect (s : State) :
    runDecoded [.addSubImm .W64 .ADD .sp .sp 32 false] s = released s := by
  simp [released, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.State.advancePC, addWithCarry64_add]

theorem multiplied_stack {base : Word} {c : Invocation base} (ready : CallReady c) :
    (multiplied c.cpu).sp = locals c.cpu :=
  (Crypto.Kzg.FrMul.ARM64.stack_preserved _).trans ready.stack

attribute [local irreducible] multiplied called

theorem released_stack {base : Word} {c : Invocation base} (ready : CallReady c) :
    (released (multiplied c.cpu)).sp = c.cpu.sp - 96#64 := by
  change (multiplied c.cpu).sp + 32#64 = _
  rw [multiplied_stack ready]
  simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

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

def finished (s : State) : State := runDecoded afterCall (multiplied s)

structure ReturnFrame {base : Word} (c : Invocation base) : Prop where
  success : (finished c.cpu).readReg64 .x0 = 0
  link : (finished c.cpu).pc = c.cpu.readReg64 .lr
  stack : (finished c.cpu).sp = c.cpu.sp
  memory : (finished c.cpu).mem = (multiplied c.cpu).mem
  status : (finished c.cpu).status = (multiplied c.cpu).status
  saves : ∀ i : Fin 12, (finished c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)

attribute [local irreducible] runDecoded

private theorem exit_effect (s : State) (aligned : (released s).spAligned = true)
    (readable : ∀ i : Fin 12, (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded afterCall s = restoreState (released (reported s)) 96#64 := by
  have split : afterCall = [zeroStatus] ++ [.addSubImm .W64 .ADD .sp .sp 32 false] ++
      Crypto.HMACSHA256.ARM64.restoreCode 96#64 := rfl
  rw [split, Crypto.Poly1305.ARM64.run_append, Crypto.Poly1305.ARM64.run_append, report_effect, release_effect]
  exact return_code _ _ aligned readable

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
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output) :
    finished c.cpu = restoreState (released (reported (multiplied c.cpu))) 96#64 := by
  exact exit_effect (multiplied c.cpu) (release_aligned _ (released_stack ready) c.savedAligned)
    (fun i => release_readable _ (released_stack ready) _ (frame_readable ready output memory i))

set_option maxRecDepth 16000 in
theorem return_frame {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output) :
    ReturnFrame c := by
  let middle := multiplied c.cpu
  have rest : middle.sp + 32#64 = c.cpu.sp - 96#64 := released_stack ready
  have aligned : (middle.sp + 32#64) &&& 15#64 = 0#64 := by rw [rest, c.savedAligned]
  have readable (i : Fin 12) : middle.mem.canRead (middle.sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [rest]
    exact frame_readable ready output memory i
  have returned : Crypto.Kzg.FrFromBytes.ARM64.Returned middle (finished c.cpu) 0 :=
    Crypto.Kzg.FrFromBytes.ARM64.tail_effect middle 0 aligned readable
  have framePC : middle.sp + 40#64 = (c.cpu.sp - 96#64) + 8#64 := by
    rw [← rest, BitVec.add_assoc]
    rfl
  have frameSP : middle.sp + 128#64 = c.cpu.sp := by
    calc
      _ = (middle.sp + 32#64) + 96#64 := by rw [BitVec.add_assoc]; rfl
      _ = _ := by rw [rest, BitVec.sub_add_cancel]
  refine ⟨returned.output, ?_, returned.stack.trans frameSP, returned.memory, returned.status, ?_⟩
  · rw [returned.pc, framePC]
    exact frame_saved ready output memory 1
  · intro i
    rw [returned.saves i, rest]
    exact frame_saved ready output memory i

end Crypto.Kzg.FrFromU64.ARM64
