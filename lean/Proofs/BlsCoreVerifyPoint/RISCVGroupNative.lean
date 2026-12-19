import Proofs.BlsG2InSubgroup.RISCVComplete
import Proofs.BlsCoreVerifyPoint.RISCVGroupSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.RISCV64 (loc slot flagRegion usage frame low)

open Crypto.RISCV64.SailPort
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)
open Crypto.BlsG2InSubgroup.RISCV64 (Resources scopeAt Program subgroupStatic subgroupPools target Tables)

open Crypto.BlsG2InSubgroup.RISCV64 (Same Complete native_pair stepsBound inputPoint Physical Retired Ambient)
open Crypto.BlsG2InSubgroup (test bit)

structure GroupAnswer (s t : CPU) : Prop where
  returned : ReturnedTo s t
  reply : (memory t).read64 (s.reg 11#5) =
    bit (BlsG2InSubgroup.test (BlsG2Double.decode (BlsG2Double.readPoint (memory s) (s.reg 10#5))))

structure GroupRun (base : Addr) (s : CPU) (e : List (List Access)) (t : CPU) : Prop where
  pc : s.pc = base
  run : ∃ (ctx : Ambient (scopeAt s)) (m n : Machine) (out : CPU),
    ScalarBoard m ∧ StateAgrees m s ∧ Retired s ctx 0 m s s e n t out
  frame : ∀ p, ¬(scopeAt s).exclusive p → t.mem.cells p = s.mem.cells p
  platform : BlsG2InSubgroup.RISCV64.Platform s t

theorem group_native (c d : Resources base) (x : c.Environment) (y : d.Environment)
    (same : Same c.cpu d.cpu) :
    ∃ e u v, e.length ≤ stepsBound ∧ GroupRun base c.cpu e u ∧ GroupRun base d.cpu e v ∧
      GroupAnswer c.cpu u ∧ GroupAnswer d.cpu v := by
  obtain ⟨_,_,_,n,l,r⟩ := native_pair x y same
  obtain ⟨_,_,left⟩ := l.history
  obtain ⟨_,_,right⟩ := r.history
  exact ⟨_,_,_,n,⟨c.pc,⟨_,_,_,_,x.board,x.state,left⟩,l.frame,l.platform⟩,
    ⟨d.pc,⟨_,_,_,_,y.board,y.state,right⟩,r.frame,r.platform⟩,
    ⟨⟨l.caller.pc,l.caller.sp,l.caller.saved 2,l.caller.saved 3,l.caller.saved 4,l.caller.saved 5,l.caller.saved 6⟩,l.value⟩,
    ⟨⟨r.caller.pc,r.caller.sp,r.caller.saved 2,r.caller.saved 3,r.caller.saved 4,r.caller.saved 5,r.caller.saved 6⟩,r.value⟩⟩

#print axioms group_native

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
