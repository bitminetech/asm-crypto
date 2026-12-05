import Proofs.BlsFp12CyclotomicSquare.ARMFragments

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (run_append callerEnter enter_caller reserveLocals addImm call_state)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.ChaCha20.ARM64 (execute)

def captured (s : Arm64.State) := runDecoded capture s

structure Pointers (start curr : Arm64.State) : Prop where
  result : curr.readReg64 .x19 = (layout start).result
  input : curr.readReg64 .x20 = (layout start).input
  work : curr.sp = (layout start).work

structure Captured (s t : Arm64.State) : Prop where
  pointers : Pointers s t
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 40#64
  live : t.status = s.status

theorem parent_valid {base : Word} (c : Invocation base) : (parent c.cpu).Valid :=
  Crypto.BlsFp12Conjugate.slice_valid _ _ _ c.stackValid
    (by change 1152 + 96 ≤ 1248; decide) (by decide)

theorem parent_inside {base : Word} (c : Invocation base) (p : Word) :
    (parent c.cpu).Contains p → (stack c.cpu).Contains p :=
  Crypto.BlsFp12Conjugate.slice_inside _ _ _ c.stackValid
    (by change 1152 + 96 ≤ 1248; decide) (by decide) p

theorem frame_write {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← parent_base]
  exact caller_region_write _ _ (parent_valid c) (fun p inside => c.writeStack p (parent_inside c p inside))
    _ _ (by change _ ≤ 96; have := i.isLt; omega)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect {base : Word} (c : Invocation base) : Captured c.cpu (captured c.cpu) := by
  rw [captured, capture, run_append, enter_caller _ _ c.stackAligned c.saveAligned (frame_write c)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [layout, reserveLocals, enteredState, runDecoded, move, addImm,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add,
      BitVec.sub_sub, BitVec.add_assoc]

theorem Pointers.source {s t : Arm64.State} (p : Pointers s t) (a : Operand) :
    t.readReg64 (inputReg a) + BitVec.ofNat 64 a.offset = a.address (layout s) := by
  cases a with
  | input i =>
    change t.readReg64 .x20 + _ = _
    rw [p.input]
    rfl
  | scratch i =>
    change t.sp + _ = _
    rw [p.work]
    rfl

theorem Pointers.destination {s t : Arm64.State} (p : Pointers s t) (d : Destination) :
    t.readReg64 (outputReg d) + BitVec.ofNat 64 d.offset = d.address (layout s) := by
  cases d with
  | output i =>
    change t.readReg64 .x19 + _ = _
    rw [p.result]
    rfl
  | scratch i =>
    change t.sp + _ = _
    rw [p.work]
    rfl

def stateArgs (site : Site) (s : Arm64.State) := runDecoded (arguments site) s

def entered (site : Site) (offset : Nat) (s : Arm64.State) := execute (call site offset) (stateArgs site s)

theorem encoded_input_offset (a : Operand) :
    (BitVec.ofNat 12 a.offset).zeroExtend 64 = BitVec.ofNat 64 a.offset := by
  cases a <;> rename_i i <;> fin_cases i <;> decide +kernel

theorem encoded_output_offset (d : Destination) :
    (BitVec.ofNat 12 d.offset).zeroExtend 64 = BitVec.ofNat 64 d.offset := by
  cases d <;> rename_i i <;> fin_cases i <;> decide +kernel

end Crypto.BlsFp12CyclotomicSquare.ARM64
