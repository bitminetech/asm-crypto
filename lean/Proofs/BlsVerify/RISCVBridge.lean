import Proofs.BlsVerify.RISCVAtCore
import Proofs.BlsVerify.RISCVSite
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsVerify.RISCV64.Stages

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
open Crypto.BlsVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : CPU}

attribute [local irreducible] start checked


attribute [local irreducible] launch
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsCoreVerify (publicKey wire key_preserved)
variable {top : Address} {ctx : Context} {g : Grant l.child.hash ctx top}

variable {sc : Crypto.Baseline.BorrowScope}

theorem Entry.worker_setup (p : Entry l msg dst base a) (fit : l.fits)
    (u : BlsCoreVerify.RISCV64.Stages.SiteForVerify l.child msg dst (coreBase base) sc g (launch base a)) :
    BlsCoreVerify.RISCV64.Stages.Setup l.child msg dst (coreBase base) sc g (launch base a) := by
  obtain ⟨room,content⟩ := p.worker fit
  apply u.setup

  refine ⟨room,content,p.child_regs fit,u.literal,?_,u.save,u.restore,u.output,u.header,u.test,u.image,u.code⟩
  have link : (launch base a).reg 1 = base + 50#64 := (p.step fit).link
  rw [link]
  have ok := u.alignedReturn
  rw [coreBase,BitVec.add_assoc] at ok
  exact ok

theorem Entry.worker_same (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.fits) (sp : a.reg 2#5 = b.reg 2#5)
    (key : publicKey l.child (memory a) = publicKey l.child (memory b))
    (sig : wire l.child (memory a) = wire l.child (memory b)) :
    BlsCoreVerify.RISCV64.Stages.Same l.child (launch base a) (launch base b) := by
  have r := p.inputs.whole fit
  have t := q.inputs.whole fit
  have i := (p.sent fit).effect l
  have j := (q.sent fit).effect l
  have eq : stack a = stack b := by rw [stack,stack,sp]
  refine ⟨?_,(key_preserved r i).trans (key.trans (key_preserved t j).symm),
    (i.wire_eq r).trans (sig.trans (j.wire_eq t).symm)⟩
  rw [(p.step fit).stack,(q.step fit).stack,p.checked_stack,q.checked_stack,eq]

#print axioms Entry.worker_setup
#print axioms Entry.worker_same

end Crypto.BlsVerify.RISCV64.Stages
