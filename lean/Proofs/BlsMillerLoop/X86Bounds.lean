import Proofs.BlsMillerLoop.X86Embed
import Proofs.BlsMillerDouble.X86Bounds
import Proofs.BlsMillerAdd.X86Bounds
import Proofs.BlsMillerLoop.Alignment

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.HMACSHA256 (stackRegion)
open BlsMiller.X86_64 (extent Bounds negPool arithmeticPool)

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Add.X86_64 (linkRegion)

variable {b : Buffers} {k : Stack} {s : X86.Cpu} {i : Nat} {add : Bool} {start : X86.Cpu}

theorem child_aligned (start : X86.Cpu) (aligned : (start.regs.get .rsp).toNat % 16 = 8) :
    (stack start).child.toNat % 16 = 8 := by
  change ((start.regs.get .rsp - 56#64) - 8#64).toNat % 16 = 8
  rw [BitVec.sub_sub,BitVec.toNat_sub]
  change (2^64 - 64 + (start.regs.get .rsp).toNat) % 2^64 % 16 = 8
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  omega

theorem DoubleArgs.alignment (a : DoubleArgs b i s) (h : Aligned b)
    (sp : (s.regs.get .rsp).toNat % 16 = 8) : BlsMiller.Aligned (BlsMillerDouble.X86_64.locations s) := by
  apply BlsMillerDouble.X86_64.alignment sp
  · exact (congrArg (fun x : Word => x.toNat % 8) a.state).trans (h.state i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.scalar).trans (h.scalar i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.line).trans (h.work)

theorem AddArgs.alignment (a : AddArgs b i s) (h : Aligned b)
    (sp : (s.regs.get .rsp).toNat % 16 = 8) : BlsMiller.Aligned (BlsMillerAdd.X86_64.locations s) := by
  apply BlsMillerAdd.X86_64.alignment sp
  · exact (congrArg (fun x : Word => x.toNat % 8) a.state).trans (h.state i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.affine).trans (h.row i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.scalar).trans (h.scalar i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.line).trans (h.work)

variable [FeatureProfile]

structure PointRegions (b : Buffers) (k : Stack) (start : X86.Cpu) (add : Bool) : Prop where
  code : ∀ i : BlsMiller.X86_64.Image add, Protected b k ((Piece.point add i).region start)
  neg : Protected b k (negPool add (anchor start (stepBase add start.rip)))
  arithmetic : ∀ op, Protected b k (arithmeticPool add (anchor start (stepBase add start.rip)) op)

theorem PointRegions.move (h : PointRegions b k start add)
    (pc : s.rip = stepBase add start.rip) :
    (∀ i : BlsMiller.X86_64.Image add, Protected b k (extent s i)) ∧
      Protected b k (negPool add s) ∧ ∀ op, Protected b k (arithmeticPool add s op) := by
  refine ⟨?_,?_⟩
  · intro i
    rw [extent,point_address pc,point_bytes start s i]
    exact h.code i
  · cases start
    cases s
    simp only at pc
    subst_vars
    exact ⟨h.neg,h.arithmetic⟩

omit [FeatureProfile] in
theorem link_eq (sp : s.regs.get .rsp = k.child) (lk : k.link = 8) : linkRegion s = k.returnSlot := by
  rw [linkRegion,Stack.returnSlot,sp,lk]

theorem DoubleArgs.bounds (a : DoubleArgs b i s) (hi : i < b.count)
    (h : PointRegions b k start false) (pc : s.rip = stepBase false start.rip)
    (fits : k.fits) (frame : Frame b k.full) (align : Aligned b)
    (top : s.regs.get .rsp = k.child) (sa : k.child.toNat % 16 = 8) (room : 1144 ≤ k.depth) (lk : k.link = 8) :
    Bounds false s (BlsMillerDouble.X86_64.locations s) 824 := by
  have r := a.row hi
  have loc : (BlsMillerDouble.X86_64.locations s).stack 824 = stackRegion k.child 1144 := by rw [double_stack,top]
  have inside : Within ((BlsMillerDouble.X86_64.locations s).stack 824) k.full := by rw [loc];exact Stack.child_in fits room
  have valid : ((BlsMillerDouble.X86_64.locations s).stack 824).Valid := by rw [loc];exact Stack.child_valid fits room
  have space := BlsMiller.Space.mk (double_geometry s) (r.extents frame valid inside)
  have al := a.alignment align (by rw [top];exact sa)
  obtain ⟨code,neg,pool⟩ := h.move pc
  refine ⟨space,al,rfl,(by decide : 320 ≤ 320),fun i => (code i).valid,fun i => (code i).fixed r inside,
    fun op => (pool op).valid,fun op => (pool op).fixed r inside,neg.valid,neg.fixed r inside,?_,?_⟩
  · rw [link_eq top lk];exact Stack.link_valid fits
  · rw [link_eq top lk];exact r.link_fixed frame fits loc room

theorem AddArgs.bounds (a : AddArgs b i s) (hi : i < b.count)
    (h : PointRegions b k start true) (pc : s.rip = stepBase true start.rip)
    (fits : k.fits) (frame : Frame b k.full) (align : Aligned b)
    (top : s.regs.get .rsp = k.child) (sa : k.child.toNat % 16 = 8) (room : 2712 ≤ k.depth) (lk : k.link = 8) :
    Bounds true s (BlsMillerAdd.X86_64.locations s) 728 := by
  have r := a.row hi
  have loc : (BlsMillerAdd.X86_64.locations s).stack 728 = stackRegion k.child 2712 := by rw [add_stack,top]
  have inside : Within ((BlsMillerAdd.X86_64.locations s).stack 728) k.full := by rw [loc];exact Stack.child_in fits room
  have valid : ((BlsMillerAdd.X86_64.locations s).stack 728).Valid := by rw [loc];exact Stack.child_valid fits room
  have space := BlsMiller.Space.mk (add_geometry s) (r.extents frame valid inside)
  have al := a.alignment align (by rw [top];exact sa)
  obtain ⟨code,neg,pool⟩ := h.move pc
  refine ⟨space,al,rfl,(by decide : 320 ≤ 1984),fun i => (code i).valid,fun i => (code i).fixed r inside,
    fun op => (pool op).valid,fun op => (pool op).fixed r inside,neg.valid,neg.fixed r inside,?_,?_⟩
  · rw [link_eq top lk];exact Stack.link_valid fits
  · rw [link_eq top lk];exact r.link_fixed frame fits loc room

#print axioms child_aligned
#print axioms DoubleArgs.alignment
#print axioms AddArgs.alignment
#print axioms PointRegions.move
#print axioms link_eq
#print axioms DoubleArgs.bounds
#print axioms AddArgs.bounds

end Crypto.BlsMillerLoop.X86_64
