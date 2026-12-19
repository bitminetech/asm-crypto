import Proofs.BlsMillerLoop.RISCVEmbed
import Proofs.BlsMillerDouble.RISCVBounds
import Proofs.BlsMillerAdd.RISCVBounds
import Proofs.BlsMillerLoop.Alignment

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.HMACSHA256 (stackRegion)
open BlsMiller.RISCV64 (extent Bounds negPool arithmeticPool)

variable {b : Buffers} {k : Stack} {s : Crypto.RISCV64.CPU} {i : Nat} {add : Bool} {start : Crypto.RISCV64.CPU}

theorem child_aligned (start : Crypto.RISCV64.CPU) (aligned : (start.reg 2).toNat % 16 = 0) :
    (stack start).child.toNat % 16 = 0 := by
  change ((start.reg 2 - 112#64) - 0#64).toNat % 16 = 0
  rw [BitVec.sub_sub,BitVec.toNat_sub]
  change (2^64 - 112 + (start.reg 2).toNat) % 2^64 % 16 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  omega

theorem DoubleArgs.alignment (a : DoubleArgs b i s) (h : Aligned b)
    (sp : (s.reg 2).toNat % 16 = 0) : BlsMiller.Aligned (BlsMillerDouble.RISCV64.locations s) := by
  apply BlsMillerDouble.RISCV64.alignment sp
  · exact (congrArg (fun x : Word => x.toNat % 8) a.state).trans (h.state i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.scalar).trans (h.scalar i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.line).trans (h.work)

theorem AddArgs.alignment (a : AddArgs b i s) (h : Aligned b)
    (sp : (s.reg 2).toNat % 16 = 0) : BlsMiller.Aligned (BlsMillerAdd.RISCV64.locations s) := by
  apply BlsMillerAdd.RISCV64.alignment sp
  · exact (congrArg (fun x : Word => x.toNat % 8) a.state).trans (h.state i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.affine).trans (h.row i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.scalar).trans (h.scalar i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.line).trans (h.work)

structure PointRegions (b : Buffers) (k : Stack) (start : Crypto.RISCV64.CPU) (add : Bool) : Prop where
  code : ∀ i : BlsMiller.RISCV64.Image add, Protected b k ((Piece.point add i).region start)
  neg : Protected b k (negPool add (anchor start (stepBase add start.pc)))
  arithmetic : ∀ op, Protected b k (arithmeticPool add (anchor start (stepBase add start.pc)) op)

theorem PointRegions.move (h : PointRegions b k start add)
    (pc : s.pc = stepBase add start.pc) :
    (∀ i : BlsMiller.RISCV64.Image add, Protected b k (extent s i)) ∧
      Protected b k (negPool add s) ∧ ∀ op, Protected b k (arithmeticPool add s op) := by
  refine ⟨?_,?_⟩
  · intro i
    rw [extent,point_address pc]
    exact h.code i
  · cases start
    cases s
    simp only at pc
    subst_vars
    exact ⟨h.neg,h.arithmetic⟩

theorem DoubleArgs.bounds (a : DoubleArgs b i s) (hi : i < b.count)
    (h : PointRegions b k start false) (pc : s.pc = stepBase false start.pc)
    (fits : k.fits) (frame : Frame b k.full) (align : Aligned b)
    (top : s.reg 2 = k.child) (sa : k.child.toNat % 16 = 0) (room : 1200 ≤ k.depth) :
    Bounds false s (BlsMillerDouble.RISCV64.locations s) 816 := by
  have r := a.row hi
  have loc : (BlsMillerDouble.RISCV64.locations s).stack 816 = stackRegion k.child 1200 := by rw [double_stack,top]
  have inside : Within ((BlsMillerDouble.RISCV64.locations s).stack 816) k.full := by rw [loc];exact Stack.child_in fits room
  have valid : ((BlsMillerDouble.RISCV64.locations s).stack 816).Valid := by rw [loc];exact Stack.child_valid fits room
  have space := BlsMiller.Space.mk (double_geometry s) (r.extents frame valid inside)
  have al := a.alignment align (by rw [top];exact sa)
  obtain ⟨code,neg,pool⟩ := h.move pc
  refine ⟨space,al,rfl,(by decide : 384 ≤ 384),fun i => (code i).valid,fun i => (code i).fixed r inside,
    fun op => (pool op).valid,fun op => (pool op).fixed r inside,neg.valid,neg.fixed r inside⟩

theorem AddArgs.bounds (a : AddArgs b i s) (hi : i < b.count)
    (h : PointRegions b k start true) (pc : s.pc = stepBase true start.pc)
    (fits : k.fits) (frame : Frame b k.full) (align : Aligned b)
    (top : s.reg 2 = k.child) (sa : k.child.toNat % 16 = 0) (room : 2784 ≤ k.depth) :
    Bounds true s (BlsMillerAdd.RISCV64.locations s) 720 := by
  have r := a.row hi
  have loc : (BlsMillerAdd.RISCV64.locations s).stack 720 = stackRegion k.child 2784 := by rw [add_stack,top]
  have inside : Within ((BlsMillerAdd.RISCV64.locations s).stack 720) k.full := by rw [loc];exact Stack.child_in fits room
  have valid : ((BlsMillerAdd.RISCV64.locations s).stack 720).Valid := by rw [loc];exact Stack.child_valid fits room
  have space := BlsMiller.Space.mk (add_geometry s) (r.extents frame valid inside)
  have al := a.alignment align (by rw [top];exact sa)
  obtain ⟨code,neg,pool⟩ := h.move pc
  refine ⟨space,al,rfl,(by decide : 384 ≤ 2064),fun i => (code i).valid,fun i => (code i).fixed r inside,
    fun op => (pool op).valid,fun op => (pool op).fixed r inside,neg.valid,neg.fixed r inside⟩

#print axioms child_aligned
#print axioms DoubleArgs.alignment
#print axioms AddArgs.alignment
#print axioms PointRegions.move
#print axioms DoubleArgs.bounds
#print axioms AddArgs.bounds

end Crypto.BlsMillerLoop.RISCV64
