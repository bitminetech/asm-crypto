import Proofs.BlsFastVerify.RISCVEncode
import Proofs.BlsCoreVerify.RISCVKeyPatch
import Proofs.BlsFastVerify.Protection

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

open Crypto.RISCV64 (Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed
  Allowed Log Scheduled Realized)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg)

variable {sc : BorrowScope} {ctx other : Ambient sc} {tick : Nat} {m n m' n' : Machine}
  {x y z x' y' : CPU} {e : Trace} {log : Log}

open Crypto.BlsAggregateKeys.RISCV64 (Public list output header listBase fullStack)

theorem SumEntry.physical (h : SumEntry l msg k base s) (v : l.Valid)
    (keep : ∀ p, l.keys.region.Contains p → sc.shared p)
    (same : BorrowAgreement sc.protected s x) : Public s x := by
  have regs := native_agree_reg same
  have bytes : ∀ p, l.keys.region.Contains p → s.mem.cells p = x.mem.cells p :=
    fun p hit => same.memory p (.inl (keep p hit))
  have src : listBase s = l.keys.base := h.landing.actual.1
  have ptr : listBase x = listBase s := regs _
  have shape : BlsAggregateKeys.RISCV64.header s = BlsAggregateKeys.RISCV64.header x := by
    rw [BlsAggregateKeys.RISCV64.header,BlsAggregateKeys.RISCV64.header,ptr,src,v.keys.read_eq bytes]
  refine ⟨same.pc,(regs _).symm,ptr.symm,(regs 11#5).symm,shape,?_,(regs _).symm⟩
  rw [list,list,← shape,h.header]
  exact v.keys.keys_eq bytes

theorem sum_public (p : Public s x) (q : Public t y) (r : Public s t) : Public x y :=
  ⟨p.pc.symm.trans (r.pc.trans q.pc),p.stack.symm.trans (r.stack.trans q.stack),
    p.input.symm.trans (r.input.trans q.input),p.output.symm.trans (r.output.trans q.output),
    p.layout.symm.trans (r.layout.trans q.layout),p.keys.symm.trans (r.keys.trans q.keys),
    p.link.symm.trans (r.link.trans q.link)⟩

noncomputable def sumAfter (s x y : CPU) := keyAfter (BlsAggregateKeys.RISCV64.sc x) s y

theorem sum_frame (same : BorrowAgreement sc.protected s x)
    (p : Addr) (out : ¬(BlsAggregateKeys.RISCV64.sc s).exclusive p) :
    (sumAfter s x y).mem.cells p = s.mem.cells p := by
  apply key_outside
  change ¬((fullStack x).Contains p ∨ (output x).Contains p)
  rw [fullStack,output,native_agree_reg same,native_agree_reg same]
  exact out

theorem SumEntry.physical_result (h : SumEntry l msg k base s) (v : Space l k msg dst)
    (keep : ∀ p, l.keys.region.Contains p → sc.shared p)
    (same : BorrowAgreement sc.protected s x)
    (inc : Included (BlsAggregateKeys.RISCV64.sc x) sc)
    (r : BlsAggregateKeys.RISCV64.Result x y) :
    BlsAggregateKeys.RISCV64.Result s (sumAfter s x y) := by
  have pub := h.physical v.valid keep same
  have dest : output s = point k := congrArg (fun p => (⟨p,144⟩ : Region)) h.landing.actual.2
  have eq : output x = output s := congrArg (fun p => (⟨p,144⟩ : Region)) pub.output.symm
  have held : ∀ p, (output s).Contains p → (BlsAggregateKeys.RISCV64.sc x).exclusive p :=
    fun p hit => Or.inr (show (output x).Contains p by rw [eq];exact hit)
  refine ⟨⟨?_,?_⟩,r.code.trans (congrArg BlsAggregateKeys.status pub.keys.symm),
    r.stack.trans pub.stack.symm,r.pc.trans pub.link.symm,
    fun i => (r.savedRegs i).trans (native_agree_reg same _)⟩
  · intro p ok
    rw [pub.keys] at ok
    have value := r.value p ok
    rw [eq,dest] at value
    rw [dest]
    exact (BlsG1Add.Standard.ARM64.point_agrees _ _ k.body v.point_valid
      (fun q hit => key_inside s y q (held q (by rw [dest];exact hit)))).trans value
  · intro bad p hit
    rw [pub.keys] at bad
    exact (key_inside s y p (held p hit)).trans ((r.failure bad p (by rw [eq];exact hit)).trans
      (same.memory p (inc.protectedAt p (.inr (held p hit)))).symm)

#print axioms SumEntry.physical
#print axioms sum_public
#print axioms sum_frame
#print axioms SumEntry.physical_result

end Crypto.BlsFastVerify.RISCV64.Stages
