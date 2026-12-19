import Proofs.BlsMillerLoop.ARMPointTable
import Proofs.BlsMillerLoop.ARMStep

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

structure PointReady (b : Buffers) (k : Stack) (base : Word) (add : Bool)
    (s : Arm64.State) : Prop where
  aligned : Aligned b
  fits : k.fits
  stack : s.sp = k.child
  sa : k.child.toNat % 16 = 0
  pc : s.pc = stepBase add base
  reads : PointReads base add s
  placed : ∀ j, (programAt base j).CodeLoaded s.mem
  live : s.status = .Running
  access : Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)

variable {b : Buffers} {k : Stack} {base : Word} {s : Arm64.State} {m : Arm64.Memory}
  {i : Nat} {add : Bool}

theorem PointReady.spAligned (v : PointReady b k base add s) : s.spAligned = true := by
  rw [Arm64.State.spAligned,v.stack]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change k.child.toNat &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact v.sa

theorem DoubleArgs.entry (a : DoubleArgs b i s) (hi : i < b.count)
    (table : PointTable b k base false m) (same : Preserves b k m (memory s))
    (v : PointReady b k base false s) (room : 1248 ≤ k.depth) :
    BlsMillerDouble.ARM64.Entry (stepBase false base) s := by
  have bounds := a.bounds hi table.regions v.fits v.access.frame v.aligned v.stack v.sa room
  have grants := a.grants hi v.access v.fits v.stack room
  have inside : Within ((BlsMillerDouble.ARM64.locations s).stack 864) k.full := by
    rw [double_stack,v.stack]
    exact Stack.child_in v.fits room
  have ctx := table.context same v.reads v.placed bounds grants (a.row hi) inside
  exact ⟨ctx,v.spAligned,v.live,v.pc⟩

theorem AddArgs.entry (a : AddArgs b i s) (hi : i < b.count)
    (table : PointTable b k base true m) (same : Preserves b k m (memory s))
    (v : PointReady b k base true s) (room : 2816 ≤ k.depth) :
    BlsMillerAdd.ARM64.Entry (stepBase true base) s := by
  have bounds := a.bounds hi table.regions v.fits v.access.frame v.aligned v.stack v.sa room
  have grants := a.grants hi v.access v.fits v.stack room
  have inside : Within ((BlsMillerAdd.ARM64.locations s).stack 768) k.full := by
    rw [add_stack,v.stack]
    exact Stack.child_in v.fits room
  have ctx := table.context same v.reads v.placed bounds grants (a.row hi) inside
  exact ⟨ctx,v.spAligned,v.live,v.pc⟩

#print axioms PointReady.spAligned
#print axioms DoubleArgs.entry
#print axioms AddArgs.entry

end Crypto.BlsMillerLoop.ARM64
