import Proofs.BlsFp2SquareStandard.ARMCall
import Proofs.BlsFp2SquareStandard.Storage

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm callerEnter enter_caller reserveLocals run_append call_state)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)

def layout (s : Arm64.State) : Layout := ⟨s.readReg64 .x1, s.readReg64 .x0, s.sp - 288#64, ⟨s.sp - 320#64, 32⟩⟩

structure Pointers (origin state : Arm64.State) : Prop where
  output : state.readReg64 .x19 = (layout origin).output
  input : state.readReg64 .x20 = (layout origin).input
  scratch : state.sp = (layout origin).scratch

structure Captured (s t : Arm64.State) : Prop where
  pointers : Pointers s t
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 40#64
  live : t.status = s.status

def captured (s : Arm64.State) := runDecoded capture s

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : Arm64.State) (sp : s.spAligned = true)
    (aligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Captured s (captured s) := by
  rw [captured, capture, run_append, enter_caller _ _ sp aligned writable]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [layout, reserveLocals, enteredState, runDecoded, move, addImm,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.sub_sub, BitVec.add_assoc]

def resolved (s : Arm64.State) (slot : Slot) : Word :=
  s.readReg64 (addressBase slot) + BitVec.ofNat 64 (offset slot)

theorem Pointers.resolve {s curr : Arm64.State} (p : Pointers s curr) (slot : Slot) :
    resolved curr slot = (layout s).resolve slot := by
  cases slot
  · simp only [resolved, addressBase, offset, Layout.resolve, p.input]
  · change curr.sp + _ = _
    rw [p.scratch]
    rfl
  · simp only [resolved, addressBase, offset, Layout.resolve, p.output]

structure Entered (site : Site) (s t : Arm64.State) : Prop where
  output : t.readReg64 .x2 = resolved s site.arguments.result
  left : t.readReg64 .x0 = resolved s site.arguments.left
  right : t.readReg64 .x1 = resolved s site.arguments.right
  dst : t.readReg64 .x19 = s.readReg64 .x19
  src : t.readReg64 .x20 = s.readReg64 .x20
  sp : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem enter_effect (site : Site) (s : Arm64.State) : Entered site s (entered site s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [entered, stateArgs, call, call_state, arguments, Site.arguments,
      addressBase, resolved, offset, runDecoded, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.lr, addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsFp2SquareStandard.ARM64
