import Proofs.BlsMillerDouble.X86Capture

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 4500000

namespace Crypto.BlsMillerDouble.X86_64

open X86
open Crypto.BlsMiller (Layout Bank Stage)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def unary : BlsMiller.Op → Bool
  | .square | .neg => true
  | _ => false

def second (l : Layout) (stage : Stage) : Val :=
  match stage.op with
  | .scaleX => l.p
  | .scaleY => l.p + 48#64
  | .square | .neg => (l.slot stage.out).base
  | _ => (l.slot stage.right).base

def prepared (stage : Stage) (s : Cpu) := execute (arguments stage) s

def argumentBytes (stage : Stage) : Nat := ((arguments stage).map Instr.len).sum

structure Prepared (l : Layout) (stage : Stage) (s t : Cpu) : Prop where
  pointers : Pointers l t
  left : t.regs.get .rdi = (l.slot stage.left).base
  secondArg : t.regs.get .rsi = second l stage
  output : t.regs.get (if unary stage.op then .rsi else .rdx) = (l.slot stage.out).base
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (argumentBytes stage)
  live : t.ms = none

theorem Pointers.bank {l : Layout} {s : Cpu} (h : Pointers l s) (b : Bank) :
    s.regs.get (bankReg b) = (l.bank b).base := by
  cases b
  · exact h.point
  · exact h.affine
  · exact h.line
  · exact h.work

private theorem after_first (regs : Regs) (x : Val) (b : Bank) :
    (regs.set .rdi x).get (bankReg b) = regs.get (bankReg b) := by
  cases b <;> rfl

private theorem after_second (regs : Regs) (x : Val) (b : Bank) :
    (regs.set .rsi x).get (bankReg b) = regs.get (bankReg b) := by
  cases b <;> rfl

theorem argument_effect (stage : Stage) (s : Cpu) (live : s.ms = none) {l : Layout}
    (p : Pointers l s) : Prepared l stage s (prepared stage s) := by
  rcases stage with ⟨op, a, b, o⟩
  cases op <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [prepared, execute, argumentBytes, arguments, address, ptr,
      lea_reg, live, second, unary, after_first, after_second, Regs.get_set_ne, Regs.get_set_same,
      p.bank, p.point, p.line, p.affine, p.work, p.sp, Layout.slot, BlsFp12Conjugate.slice,
      BitVec.ofNat_add, BitVec.add_assoc] <;> rw [p.affine.symm.trans p.scalar]

def calleeAddress (adx : Bool) (base : Val) (stage : Stage) := base + BitVec.ofInt 64 (delta adx stage.op)
def resume (base : Val) (offset : Nat) := base + BitVec.ofNat 64 (offset + 5)

def entered (adx : Bool) (base : Val) (stage : Stage) (offset : Nat) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base offset)
    rip := calleeAddress adx base stage}

theorem call_effect (adx : Bool) (base : Val) (stage : Stage) (offset : Nat) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 offset)
    (live : s.ms = none) (receiver : X86.canonical (calleeAddress adx base stage) = true) :
    step (call adx stage offset) s = entered adx base stage offset s := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (delta adx stage.op - offset - 5) =
      calleeAddress adx base stage := by
    rw [pc, calleeAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_natCast]
    rw [show 5#64 = BitVec.ofInt 64 5 from rfl]
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 2
    omega
  have back : s.rip + 5#64 = resume base offset := by
    rw [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have safe : X86.canonical (s.rip + 5#64 + BitVec.ofInt 64 (delta adx stage.op - offset - 5)) = true :=
    address ▸ receiver
  rw [call, step_call_rel _ live safe, entered, address, back]
  rfl

#print axioms Pointers.bank
#print axioms argument_effect
#print axioms call_effect

end Crypto.BlsMillerDouble.X86_64
