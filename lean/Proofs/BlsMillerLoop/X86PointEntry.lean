import Proofs.BlsMillerLoop.X86PointTable
import Proofs.BlsMillerLoop.X86Step

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline (Authority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsMiller.X86_64 (arithmeticPool)
open Crypto.BlsG2Add.X86_64 (linkRegion CanRead)
variable [FeatureProfile]

structure PointReady (b : Buffers) (k : Stack) (start : X86.Cpu) (add : Bool)
    (s : X86.Cpu) (auth : Authority) : Prop where
  aligned : Aligned b
  fits : k.fits
  stack : s.regs.get .rsp = k.child
  sa : k.child.toNat % 16 = 8
  pc : s.rip = stepBase add start.rip
  reads : PointReads start add auth
  placed : Placed start s auth
  live : s.ms = none
  link : k.link = 8
  target : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  access : Access b k.full (fun p => X86.canonical p = true ∧ auth.readable p)
    (fun p => X86.canonical p = true ∧ auth.writable p)

variable {b : Buffers} {k : Stack} {start : X86.Cpu} {s : X86.Cpu} {m : Arm64.Memory}
  {i : Nat} {add : Bool} {auth : Authority}

theorem PointReady.returnSlot (v : PointReady b k start add s auth) : CanRead (linkRegion s) auth := by
  rw [link_eq v.stack v.link]
  exact fun p hit => v.access.reads p (.inr (.inr (.inr (Stack.link_in v.fits p hit))))

theorem PointTable.alignment (h : PointTable b k start add m)
    (pc : s.rip = stepBase add start.rip) : (arithmeticPool add s .multiply).base.toNat % 8 = 0 := by
  cases start
  cases s
  simp only at pc
  subst_vars
  exact h.aligned

theorem DoubleArgs.entry (a : DoubleArgs b i s) (hi : i < b.count)
    (table : PointTable b k start false m) (same : Preserves b k m (memory s))
    (v : PointReady b k start false s auth) (room : 1144 ≤ k.depth) :
    BlsMillerDouble.X86_64.Entry s auth := by
  have bounds := a.bounds hi table.regions v.pc v.fits v.access.frame v.aligned v.stack v.sa room v.link
  have grants := a.grants hi v.access v.fits v.stack room
  have inside : Within ((BlsMillerDouble.X86_64.locations s).stack 824) k.full := by
    rw [double_stack,v.stack]
    exact Stack.child_in v.fits room
  have ctx := table.context v.pc same v.reads v.placed bounds grants (a.row hi) inside
  exact ⟨ctx,v.live,table.alignment v.pc,v.returnSlot,v.target⟩

theorem AddArgs.entry (a : AddArgs b i s) (hi : i < b.count)
    (table : PointTable b k start true m) (same : Preserves b k m (memory s))
    (v : PointReady b k start true s auth) (room : 2712 ≤ k.depth) :
    BlsMillerAdd.X86_64.Entry s auth := by
  have bounds := a.bounds hi table.regions v.pc v.fits v.access.frame v.aligned v.stack v.sa room v.link
  have grants := a.grants hi v.access v.fits v.stack room
  have inside : Within ((BlsMillerAdd.X86_64.locations s).stack 728) k.full := by
    rw [add_stack,v.stack]
    exact Stack.child_in v.fits room
  have ctx := table.context v.pc same v.reads v.placed bounds grants (a.row hi) inside
  exact ⟨ctx,v.live,table.alignment v.pc,v.returnSlot,v.target⟩

#print axioms PointReady.returnSlot
#print axioms PointTable.alignment
#print axioms DoubleArgs.entry
#print axioms AddArgs.entry

end Crypto.BlsMillerLoop.X86_64
