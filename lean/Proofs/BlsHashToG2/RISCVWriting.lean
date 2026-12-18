import Proofs.BlsHashToG2.RISCVAffineEnter

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
variable {sc : BorrowScope}

open Crypto.BlsXmd.ARM64 (Same)
variable {count off : Nat} {site : CallSite} {u : CPU}

structure Writing (l : Layout) (base : Address) (a : CPU) (count off : Nat)
    (s : CPU) : Prop where
  exit : Exit a s
  packed : Packing l (a.reg 2) 3392 304 count a.mem s.mem
  pc : s.pc = base + BitVec.ofNat 64 off
  output : s.reg 20#5 = l.output

theorem packing_view (h : Packing l (a.reg 2) 3392 304 count a.mem s.mem) :
    View l a s := ⟨h.access,h.frame⟩

theorem Writing.view (h : Writing l base a count off s) : View l a s :=
  packing_view h.packed

theorem Exit.back (x : Exit a s) (e : Entered site base s u)
    (stack : t.reg 2#5 = u.reg 2#5) (gp : t.reg 3#5 = u.reg 3#5) (tp : t.reg 4#5 = u.reg 4#5)
    (same : Same u.mem t.mem (stackRegion (a.reg 2) 112)) : Exit a t := by
  rw [e.memory] at same
  exact ⟨x.valid,stack.trans (e.stack.trans x.stack),x.saved.trans same,
    gp.trans (e.gp.trans x.gp),tp.trans (e.tp.trans x.tp)⟩

#print axioms packing_view
#print axioms Writing.view
#print axioms Exit.back

end Crypto.BlsHashToG2.RISCV64.Stages
