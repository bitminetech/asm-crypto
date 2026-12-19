import Proofs.BlsEthFastAggregateVerify.RISCVAtCore
import Proofs.BlsEthFastAggregateVerify.RISCVSite
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : CPU}

attribute [local irreducible] start checked screen


attribute [local irreducible] launch
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsCoreVerify (wire)
variable {top : Address} {ctx : Context} {g : Grant l.child.hash ctx top}

variable {sc : Crypto.Baseline.BorrowScope}

theorem Entry.worker_setup (p : Entry l msg dst base a) (fit : l.verifies)
    (u : BlsFastVerify.RISCV64.Stages.SiteForEthereum l.child msg dst (coreBase base) sc g (launch base a)) :
    BlsFastVerify.RISCV64.Stages.Setup l.child msg dst (coreBase base) sc g (launch base a) := by
  obtain ⟨room,content⟩ := p.worker fit
  apply u.setup

  refine ⟨room,content,p.child_regs fit,?_,u.save,u.restore,u.output,u.image,u.code⟩
  have link : (launch base a).reg 1 = base + 58#64 := (p.step fit).link
  rw [link]
  have ok := u.alignedReturn
  rw [coreBase,BitVec.add_assoc] at ok
  exact ok

theorem frame_same {u v : CPU} (r : Space l (stack a) msg dst) (t : Space l (stack b) msg dst)
    (i : Frame (stack a) (memory a) (memory u)) (j : Frame (stack b) (memory b) (memory v))
    (sp : u.reg 2#5 = v.reg 2#5)
    (key : l.keys.keys (memory a) = l.keys.keys (memory b))
    (sig : wire (l.child.core (stack a)) (memory a) = wire (l.child.core (stack b)) (memory b)) :
    BlsFastVerify.RISCV64.Stages.Same l.child u v :=
  ⟨sp,(i.keys_eq r).trans (key.trans (j.keys_eq t).symm),
    (i.wire_eq r).trans (sig.trans (j.wire_eq t).symm)⟩

theorem Entry.worker_same (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.verifies) (sp : a.reg 2#5 = b.reg 2#5)
    (key : l.keys.keys (memory a) = l.keys.keys (memory b))
    (sig : wire (l.child.core (stack a)) (memory a) = wire (l.child.core (stack b)) (memory b)) :
    BlsFastVerify.RISCV64.Stages.Same l.child (launch base a) (launch base b) := by
  have r := p.inputs
  have t := q.inputs
  have i := p.sent fit
  have j := q.sent fit
  have eq : stack a = stack b := by rw [stack,stack,sp]
  refine frame_same r t i j ?_ key sig
  rw [(p.step fit).stack,(q.step fit).stack,p.screen_stack,q.screen_stack,eq]

#print axioms Entry.worker_setup
#print axioms frame_same
#print axioms Entry.worker_same

end Crypto.BlsEthFastAggregateVerify.RISCV64.Stages
