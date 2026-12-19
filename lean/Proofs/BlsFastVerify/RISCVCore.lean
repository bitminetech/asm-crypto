import Proofs.BlsFastVerify.RISCVPath
import Proofs.BlsVerify.RISCVSite
import Proofs.BlsVerify.Landing

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

open Crypto.BlsFastVerify.Image
open Crypto.BlsVerify (Nested)
open Crypto.BlsCoreVerify (wire publicKey)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)

variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

def coreBase (base : Addr) := base + BitVec.ofInt 64 riscvCoreDelta

theorem Landing.nested (h : Landing l msg (stack a) base .core s) :
    Nested (stack a) (BlsCoreVerify.RISCV64.Stages.stack s) :=
  ⟨h.sp,by change 4080 ≤ 4080; exact le_rfl⟩

theorem Landing.worker_regs (h : Landing l msg k base .core s) :
    BlsCoreVerify.RISCV64.Stages.EntryRegs (l.core k) msg (coreBase base) s := by
  obtain ⟨key,message,sig,work,out⟩ := h.actual
  exact ⟨h.pc,key,message,sig,work,out⟩

theorem Landing.worker (h : Landing l msg (stack a) base .core s)
    (v : Space l (stack a) msg dst) (c : Contents l msg dst (memory a))
    (e : Effect l (stack a) (memory a) (memory s)) :
    BlsCoreVerify.Arguments (l.core (stack a)) (BlsCoreVerify.RISCV64.Stages.stack s) msg dst ∧
    BlsCoreVerify.Contents (l.core (stack a)) msg dst (memory s) := by
  have t := c.keep v e
  exact ⟨v.worker h.nested,t.message,t.tag⟩

theorem Landing.worker_same (h : Landing l msg k base .core s)
    (q : Landing l msg k base .core t)
    (key : publicKey (l.core k) (memory s) = publicKey (l.core k) (memory t))
    (sig : wire (l.core k) (memory s) = wire (l.core k) (memory t)) :
    BlsCoreVerify.RISCV64.Stages.Same (l.core k) s t :=
  ⟨h.sp.trans q.sp.symm,key,sig⟩

variable {sc : Crypto.Baseline.BorrowScope}

theorem Landing.worker_setup (h : Landing l msg (stack a) base .core s)
    (p : Entry l msg dst base a)
    (e : Effect l (stack a) (memory a) (memory s))
    (aligned : (base + 86#64) &&& ~~~(1#64) = base + 86#64)
    (u : BlsCoreVerify.RISCV64.Stages.SiteForVerify (l.core (stack a)) msg dst (coreBase base) sc g s) :
    BlsCoreVerify.RISCV64.Stages.Setup (l.core (stack a)) msg dst (coreBase base) sc g s := by
  obtain ⟨room,content⟩ := h.worker p.inputs p.data e
  apply u.setup

  refine ⟨room,content,h.worker_regs,u.literal,?_,u.save,u.restore,u.output,u.header,u.test,u.image,u.code⟩
  have link : s.reg 1 = base + 86#64 := h.link
  rw [link]
  exact aligned

#print axioms Landing.nested
#print axioms Landing.worker_regs
#print axioms Landing.worker
#print axioms Landing.worker_same
#print axioms Landing.worker_setup

end Crypto.BlsFastVerify.RISCV64.Stages
