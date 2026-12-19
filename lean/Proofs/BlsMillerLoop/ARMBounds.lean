import Proofs.BlsMillerLoop.ARMLinked
import Proofs.BlsMillerDouble.ARMBounds
import Proofs.BlsMillerAdd.ARMBounds
import Proofs.BlsMillerLoop.Alignment

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.HMACSHA256 (stackRegion)
open BlsMiller.ARM64 (extent Bounds negPool constantPool squaredPool squarePool)

def Piece.region (base : Word) : Piece → Region
  | .wrapper => ⟨base,Keccak256.byteLength Image.arm64Instructions⟩
  | .line i => BlsFp12MulLineStandard.ARM64.codeArea (lineBase base) i
  | .square i => BlsFp12Square.ARM64.codeArea (squareBase base) i
  | .point add i => extent add (stepBase add base) i

variable {b : Buffers} {k : Stack} {s : Arm64.State} {i : Nat} {add : Bool} {base : Word}

theorem child_aligned (start : Arm64.State) (aligned : (start.sp).toNat % 16 = 0) :
    (stack start).child.toNat % 16 = 0 := by
  change ((start.sp - 96#64) - 0#64).toNat % 16 = 0
  rw [BitVec.sub_sub,BitVec.toNat_sub]
  change (2^64 - 96 + (start.sp).toNat) % 2^64 % 16 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  omega

theorem DoubleArgs.alignment (a : DoubleArgs b i s) (h : Aligned b)
    (sp : (s.sp).toNat % 16 = 0) : BlsMiller.Aligned (BlsMillerDouble.ARM64.locations s) := by
  apply BlsMillerDouble.ARM64.alignment sp
  · exact (congrArg (fun x : Word => x.toNat % 8) a.state).trans (h.state i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.scalar).trans (h.scalar i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.line).trans (h.work)

theorem AddArgs.alignment (a : AddArgs b i s) (h : Aligned b)
    (sp : (s.sp).toNat % 16 = 0) : BlsMiller.Aligned (BlsMillerAdd.ARM64.locations s) := by
  apply BlsMillerAdd.ARM64.alignment sp
  · exact (congrArg (fun x : Word => x.toNat % 8) a.state).trans (h.state i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.affine).trans (h.row i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.scalar).trans (h.scalar i)
  · exact (congrArg (fun x : Word => x.toNat % 8) a.line).trans (h.work)

structure PointRegions (b : Buffers) (k : Stack) (base : Word) (add : Bool) : Prop where
  code : ∀ i : BlsMiller.ARM64.Image add, Protected b k ((Piece.point add i).region base)
  neg : Protected b k (negPool add (stepBase add base))
  pool : Protected b k (constantPool add (stepBase add base))
  square : ∀ op, Protected b k (squarePool add (stepBase add base) op)
  squared : Protected b k (squaredPool add (stepBase add base))
  aligned : (stepBase add base).toNat % 8 = 0

theorem DoubleArgs.bounds (a : DoubleArgs b i s) (hi : i < b.count)
    (h : PointRegions b k base false)
    (fits : k.fits) (frame : Frame b k.full) (align : Aligned b)
    (top : s.sp = k.child) (sa : k.child.toNat % 16 = 0) (room : 1248 ≤ k.depth) :
    Bounds false (stepBase false base) (BlsMillerDouble.ARM64.locations s) 864 := by
  have r := a.row hi
  have loc : (BlsMillerDouble.ARM64.locations s).stack 864 = stackRegion k.child 1248 := by rw [double_stack,top]
  have inside : Within ((BlsMillerDouble.ARM64.locations s).stack 864) k.full := by rw [loc];exact Stack.child_in fits room
  have valid : ((BlsMillerDouble.ARM64.locations s).stack 864).Valid := by rw [loc];exact Stack.child_valid fits room
  have space := BlsMiller.Space.mk (double_geometry s) (r.extents frame valid inside)
  have al := a.alignment align (by rw [top];exact sa)
  exact ⟨space,al,rfl,(by decide : 384 ≤ 384),fun i => (h.code i).valid,fun i => (h.code i).fixed r inside,
    h.pool.valid,h.pool.fixed r inside,fun op => (h.square op).valid,
    fun op => (h.square op).fixed r inside,h.squared.valid,h.squared.fixed r inside,
    h.neg.valid,h.neg.fixed r inside,h.aligned⟩

theorem AddArgs.bounds (a : AddArgs b i s) (hi : i < b.count)
    (h : PointRegions b k base true)
    (fits : k.fits) (frame : Frame b k.full) (align : Aligned b)
    (top : s.sp = k.child) (sa : k.child.toNat % 16 = 0) (room : 2816 ≤ k.depth) :
    Bounds true (stepBase true base) (BlsMillerAdd.ARM64.locations s) 768 := by
  have r := a.row hi
  have loc : (BlsMillerAdd.ARM64.locations s).stack 768 = stackRegion k.child 2816 := by rw [add_stack,top]
  have inside : Within ((BlsMillerAdd.ARM64.locations s).stack 768) k.full := by rw [loc];exact Stack.child_in fits room
  have valid : ((BlsMillerAdd.ARM64.locations s).stack 768).Valid := by rw [loc];exact Stack.child_valid fits room
  have space := BlsMiller.Space.mk (add_geometry s) (r.extents frame valid inside)
  have al := a.alignment align (by rw [top];exact sa)
  exact ⟨space,al,rfl,(by decide : 384 ≤ 2048),fun i => (h.code i).valid,fun i => (h.code i).fixed r inside,
    h.pool.valid,h.pool.fixed r inside,fun op => (h.square op).valid,
    fun op => (h.square op).fixed r inside,h.squared.valid,h.squared.fixed r inside,
    h.neg.valid,h.neg.fixed r inside,h.aligned⟩

#print axioms child_aligned
#print axioms DoubleArgs.alignment
#print axioms AddArgs.alignment
#print axioms DoubleArgs.bounds
#print axioms AddArgs.bounds

end Crypto.BlsMillerLoop.ARM64
