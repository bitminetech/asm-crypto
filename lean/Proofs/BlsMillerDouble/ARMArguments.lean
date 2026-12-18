import Proofs.BlsMillerDouble.ARMCapture
import Proofs.Poly1305.ARM64Linked

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 5600000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Layout Bank Stage Slot)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Arm64 (State Reg)

def unary : BlsMiller.Op → Bool
  | .square | .neg => true
  | _ => false

def second (l : Layout) (stage : Stage) : Word :=
  match stage.op with
  | .scaleX => l.p
  | .scaleY => l.p + 48#64
  | .square | .neg => (l.slot stage.out).base
  | _ => (l.slot stage.right).base

def prepared (stage : Stage) (s : State) := runDecoded (arguments stage) s

structure Prepared (l : Layout) (stage : Stage) (s t : State) : Prop where
  pointers : Pointers l t
  left : t.readReg64 .x0 = (l.slot stage.left).base
  secondArg : t.readReg64 .x1 = second l stage
  output : t.readReg64 (if unary stage.op then .x1 else .x2) = (l.slot stage.out).base
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * (arguments stage).length)
  live : t.status = s.status

theorem Pointers.bank {l : Layout} {s : State} (h : Pointers l s) (b : Bank) :
    s.readReg64 (bankReg b) = (l.bank b).base := by
  cases b
  · exact h.point
  · exact h.affine
  · exact h.line
  · exact h.work

private theorem ptr_step (s : State) (d r : Reg) (off : Nat) :
    Arm64.execInstWithSvc Arm64.noSyscalls (ptr d r off) s =
      (s.writeReg64 d (s.readReg64 r + (BitVec.ofNat 12 off).zeroExtend 64)).advancePC := by
  simp [ptr, addImm, Arm64.execInstWithSvc, Arm64.evalAddSub, State.readReg, State.writeReg,
    addWithCarry64_add]

private theorem expand (k : Slot) :
    (BitVec.ofNat 12 (96 * k.index)).zeroExtend 64 = BitVec.ofNat 64 (96 * k.index) := by
  cases k <;> rfl

private theorem after_first (s : State) (x : Word) (b : Bank) :
    (s.writeReg64 .x0 x).advancePC.readReg64 (bankReg b) = s.readReg64 (bankReg b) := by
  cases b <;> rfl

private theorem after_second (s : State) (x : Word) (b : Bank) :
    (s.writeReg64 .x1 x).advancePC.readReg64 (bankReg b) = s.readReg64 (bankReg b) := by
  cases b <;> rfl

theorem argument_effect (stage : Stage) (s : State) {l : Layout}
    (p : Pointers l s) : Prepared l stage s (prepared stage s) := by
  rcases stage with ⟨op, a, b, o⟩
  cases op <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [prepared, arguments, List.cons_append, List.nil_append, address, runDecoded,
      ptr_step, after_first, after_second, p.bank, expand] <;>
    simp (config := {decide := true}) [second, Layout.slot, BlsFp12Conjugate.slice,
      State.writeReg64, State.advancePC, State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc] <;>
    first | exact p.point | exact p.affine | exact p.scalar | exact p.work | exact p.line | exact p.sp

def entered (stage : Stage) (offset : Nat) (s : State) := execute (call stage offset) (prepared stage s)

theorem call_effect (base : Word) (stage : Stage) (offset : Nat) (s : State)
    (pc : (prepared stage s).pc = base + BitVec.ofNat 64 offset) :
    let t := entered stage offset s
    t.pc = base + BitVec.ofInt 64 (delta stage.op) ∧
    t.readReg64 .lr = base + BitVec.ofNat 64 (offset + 4) ∧ t.mem = (prepared stage s).mem := by
  have disp : BitVec.ofNat 64 offset + BitVec.ofInt 64 (delta stage.op - offset) =
      BitVec.ofInt 64 (delta stage.op) := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 1
    omega
  dsimp only [entered, call]
  rw [call_state]
  refine ⟨?_, ?_, rfl⟩
  · change (prepared stage s).pc + _ = _
    rw [pc, BitVec.add_assoc, disp]
  · change ((prepared stage s).writeReg64 .lr ((prepared stage s).pc + 4#64)).readReg64 .lr = _
    simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, pc, BitVec.ofNat_add, BitVec.add_assoc]

#print axioms Pointers.bank
#print axioms argument_effect
#print axioms call_effect

end Crypto.BlsMillerDouble.ARM64
