import Proofs.BlsMillerLoop.RISCVPointTable
import Proofs.BlsMillerLoop.RISCVStep

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

structure PointReady (b : Buffers) (k : Stack) (start : Crypto.RISCV64.CPU) (add : Bool)
    (s : Crypto.RISCV64.CPU) : Prop where
  aligned : Aligned b
  fits : k.fits
  stack : s.reg 2 = k.child
  sa : k.child.toNat % 16 = 0
  pc : s.pc = stepBase add start.pc
  reads : PointReads start add s
  placed : Mapped start s
  access : Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)

variable {b : Buffers} {k : Stack} {start : Crypto.RISCV64.CPU} {s : Crypto.RISCV64.CPU} {m : Arm64.Memory}
  {i : Nat} {add : Bool}

theorem DoubleArgs.entry (a : DoubleArgs b i s) (hi : i < b.count)
    (table : PointTable b k start false m) (same : Preserves b k m (memory s))
    (v : PointReady b k start false s) (room : 1200 ≤ k.depth) :
    BlsMiller.RISCV64.Resources false s (BlsMillerDouble.RISCV64.locations s) 816 := by
  have bounds := a.bounds hi table.regions v.pc v.fits v.access.frame v.aligned v.stack v.sa room
  have grants := a.grants hi v.access v.fits v.stack room
  have inside : Within ((BlsMillerDouble.RISCV64.locations s).stack 816) k.full := by
    rw [double_stack,v.stack]
    exact Stack.child_in v.fits room
  have ctx := table.resources v.pc same v.reads v.placed bounds grants (a.row hi) inside
  exact ctx

theorem AddArgs.entry (a : AddArgs b i s) (hi : i < b.count)
    (table : PointTable b k start true m) (same : Preserves b k m (memory s))
    (v : PointReady b k start true s) (room : 2784 ≤ k.depth) :
    BlsMiller.RISCV64.Resources true s (BlsMillerAdd.RISCV64.locations s) 720 := by
  have bounds := a.bounds hi table.regions v.pc v.fits v.access.frame v.aligned v.stack v.sa room
  have grants := a.grants hi v.access v.fits v.stack room
  have inside : Within ((BlsMillerAdd.RISCV64.locations s).stack 720) k.full := by
    rw [add_stack,v.stack]
    exact Stack.child_in v.fits room
  have ctx := table.resources v.pc same v.reads v.placed bounds grants (a.row hi) inside
  exact ctx

#print axioms DoubleArgs.entry
#print axioms AddArgs.entry

end Crypto.BlsMillerLoop.RISCV64
