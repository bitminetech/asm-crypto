import Proofs.BlsMillerDouble.RISCVCapture

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3900000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMiller (Layout Bank Stage)
open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance pc_advance pc_put memory_advance memory_put)
open Crypto.Poly1305.RISCV64 (execute scalar)

def unary : BlsMiller.Op → Bool
  | .square | .neg => true
  | _ => false

def second (l : Layout) (stage : Stage) : Addr :=
  match stage.op with
  | .scaleX => l.p
  | .scaleY => l.p + 48#64
  | .square | .neg => (l.slot stage.out).base
  | _ => (l.slot stage.right).base

def prepared (stage : Stage) (s : CPU) := execute (arguments stage) s

def argumentBytes (stage : Stage) : Nat :=
  (arguments stage).foldl (fun n op => n + op.width) 0

structure Prepared (l : Layout) (stage : Stage) (s t : CPU) : Prop where
  pointers : Pointers l t
  left : t.reg 10 = (l.slot stage.left).base
  secondArg : t.reg 11 = second l stage
  output : t.reg (if unary stage.op then 11 else 12) = (l.slot stage.out).base
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (argumentBytes stage)

theorem Pointers.bank {l : Layout} {s : CPU} (h : Pointers l s) (b : Bank) :
    s.reg (bankReg b) = (l.bank b).base := by
  cases b
  · exact h.point
  · exact h.affine
  · exact h.line
  · exact h.work

private theorem ptr_step (s : CPU) (d r : Reg) (off : Nat) :
    (ptr d r off).step s =
      (s.advance (ptr d r off).width).put d (s.reg r + BitVec.ofNat 64 off) := by
  unfold ptr
  split
  · rename_i h
    subst off
    change (s.advance 2).put d (s.reg 0 + s.reg r) = (s.advance 2).put d (s.reg r + 0)
    rw [reg_zero]
    simp
  · rfl

private theorem after_first (s : CPU) (x : Addr) (b : Bank) :
    (s.put 10 x).reg (bankReg b) = s.reg (bankReg b) := by
  cases b <;> simp [reg_put, bankReg]

private theorem after_second (s : CPU) (x : Addr) (b : Bank) :
    (s.put 11 x).reg (bankReg b) = s.reg (bankReg b) := by
  cases b <;> simp [reg_put, bankReg]

theorem argument_effect (stage : Stage) (s : CPU) {l : Layout}
    (p : Pointers l s) : Prepared l stage s (prepared stage s) := by
  rcases stage with ⟨op, a, b, o⟩
  cases op <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [prepared, execute, arguments, List.cons_append, List.nil_append, List.foldl_cons,
      List.foldl_nil, address, ptr_step, after_first, after_second, reg_advance, pc_put, pc_advance,
      memory_put, memory_advance, p.bank] <;>
    simp [reg_put, reg_advance,
      unary, second, Layout.slot, BlsFp12Conjugate.slice, argumentBytes,
      arguments, address, BitVec.ofNat_add, BitVec.add_assoc] <;>
    first | exact p.point | exact p.affine | exact p.scalar | exact p.line | exact p.work | exact p.sp

def entered (stage : Stage) (offset : Nat) (s : CPU) : CPU := (call stage offset).step (prepared stage s)

theorem call_effect (base : Addr) (stage : Stage) (offset : Nat) (s : CPU)
    (pc : (prepared stage s).pc = base + BitVec.ofNat 64 offset) :
    let t := entered stage offset s
    t.pc = base + BitVec.ofInt 64 (delta stage.op) ∧
    t.reg 1 = base + BitVec.ofNat 64 (offset + 4) ∧ t.mem = (prepared stage s).mem := by
  have disp : BitVec.ofNat 64 offset + BitVec.ofInt 64 (delta stage.op - offset) =
      BitVec.ofInt 64 (delta stage.op) := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 1
    omega
  refine ⟨?_, ?_, rfl⟩
  · change (prepared stage s).pc + _ = _
    rw [pc, BitVec.add_assoc, disp]
  · change ((prepared stage s).put 1 ((prepared stage s).pc + 4#64)).reg 1 = _
    rw [reg_put, pc]
    simp [BitVec.ofNat_add, BitVec.add_assoc]

#print axioms Pointers.bank
#print axioms argument_effect
#print axioms call_effect

end Crypto.BlsMillerDouble.RISCV64
