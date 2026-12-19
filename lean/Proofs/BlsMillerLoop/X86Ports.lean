import Proofs.BlsMillerLoop.Stack
import Proofs.BlsMillerDouble.X86Capture
import Proofs.BlsMillerAdd.X86Capture
import Proofs.BlsFp12Square.X86Invocation
import Proofs.BlsFp12MulLineStandard.X86Invocation

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMiller (Geometry Layout Grants)

def buffers (s : X86.Cpu) : Buffers :=
  ⟨s.regs.get .rdi,s.regs.get .rsi,(s.regs.get .rdx).toNat,s.regs.get .rcx⟩

def stack (s : X86.Cpu) : Stack := ⟨s.regs.get .rsp,56,8,2712⟩

variable {s : X86.Cpu} {b : Buffers} {i : Nat} {k : Stack}

theorem stack_total (s : X86.Cpu) : (stack s).size = 2776 := rfl

structure DoubleArgs (b : Buffers) (i : Nat) (s : X86.Cpu) : Prop where
  state : s.regs.get .rdi = b.row i + 288#64
  scalar : s.regs.get .rsi = b.row i + 192#64
  line : s.regs.get .rdx = b.work

theorem DoubleArgs.row (h : DoubleArgs b i s) (hi : i < b.count) :
    AtRow b i (BlsMillerDouble.X86_64.locations s) :=
  ⟨hi,h.state,h.scalar,(by intro bad;cases bad),h.line⟩

theorem double_geometry (s : X86.Cpu) : Geometry (BlsMillerDouble.X86_64.locations s) 824 := by
  constructor
  · simp only [BlsMillerDouble.X86_64.locations,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · change 768 ≤ 824;decide
  · change 0 < 320;decide

theorem double_stack (s : X86.Cpu) :
    (BlsMillerDouble.X86_64.locations s).stack 824 = stackRegion (s.regs.get .rsp) 1144 := rfl

theorem DoubleArgs.grants (h : DoubleArgs b i s) (hi : i < b.count)
    {read write : Word → Prop} (access : Access b k.full read write) (fits : k.fits)
    (top : s.regs.get .rsp = k.child) (room : 1144 ≤ k.depth) :
    Grants (BlsMillerDouble.X86_64.locations s) 824 read write := by
  apply (h.row hi).grants access (double_geometry s)
  · rw [double_stack,top];exact Stack.child_valid fits room
  · rw [double_stack,top];exact Stack.child_in fits room

structure AddArgs (b : Buffers) (i : Nat) (s : X86.Cpu) : Prop where
  state : s.regs.get .rdi = b.row i + 288#64
  affine : s.regs.get .rsi = b.row i
  scalar : s.regs.get .rdx = b.row i + 192#64
  line : s.regs.get .rcx = b.work

theorem AddArgs.row (h : AddArgs b i s) (hi : i < b.count) :
    AtRow b i (BlsMillerAdd.X86_64.locations s) :=
  ⟨hi,h.state,h.scalar,fun _ => h.affine,h.line⟩

theorem add_geometry (s : X86.Cpu) : Geometry (BlsMillerAdd.X86_64.locations s) 728 := by
  constructor
  · simp only [BlsMillerAdd.X86_64.locations,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · change 672 ≤ 728;decide
  · change 0 < 1984;decide

theorem add_stack (s : X86.Cpu) :
    (BlsMillerAdd.X86_64.locations s).stack 728 = stackRegion (s.regs.get .rsp) 2712 := rfl

theorem AddArgs.grants (h : AddArgs b i s) (hi : i < b.count)
    {read write : Word → Prop} (access : Access b k.full read write) (fits : k.fits)
    (top : s.regs.get .rsp = k.child) (room : 2712 ≤ k.depth) :
    Grants (BlsMillerAdd.X86_64.locations s) 728 read write := by
  apply (h.row hi).grants access (add_geometry s)
  · rw [add_stack,top];exact Stack.child_valid fits room
  · rw [add_stack,top];exact Stack.child_in fits room

theorem square_stack (s : X86.Cpu) : BlsFp12Square.X86_64.frame s = stackRegion (s.regs.get .rsp) 2344 := rfl

theorem mullinestandard_stack (s : X86.Cpu) : BlsFp12MulLineStandard.X86_64.frame s = stackRegion (s.regs.get .rsp) 1704 := rfl

theorem stack_room (s : X86.Cpu) :
    1144 ≤ (stack s).depth ∧ 2712 ≤ (stack s).depth ∧
    2344 ≤ (stack s).depth ∧ 1704 ≤ (stack s).depth := by
  change 1144 ≤ 2712 ∧ 2712 ≤ 2712 ∧ 2344 ≤ 2712 ∧ 1704 ≤ 2712
  decide

#print axioms stack_total
#print axioms DoubleArgs.row
#print axioms double_geometry
#print axioms double_stack
#print axioms DoubleArgs.grants
#print axioms AddArgs.row
#print axioms add_geometry
#print axioms add_stack
#print axioms AddArgs.grants
#print axioms square_stack
#print axioms mullinestandard_stack
#print axioms stack_room

end Crypto.BlsMillerLoop.X86_64
