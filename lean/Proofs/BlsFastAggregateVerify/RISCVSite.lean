import Proofs.BlsFastVerify.RISCVVisit

set_option autoImplicit false
set_option maxHeartbeats 3200000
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

open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.RISCV64 (Context Plain)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
variable {top : Addr} {c : Context} {g : Grant l.hash c top}


open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastVerify.Image

/-- Permissions, executable images and component resources of the fast worker. -/
structure SiteForAggregate (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Addr) (sc : BorrowScope) (g : Grant l.hash c top) (a : CPU) : Prop where
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 192 + savedOffset 192 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read ((stack a).body + savedOffset 192 slot) .double).permitted a.mem = true
  output : (Access.write l.valid .double).permitted a.mem = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeLoadedAt base s
  code : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeGrants riscvInstructions base s
  alignedReturn : (base + 178#64) &&& ~~~(1#64) = base + 178#64
  sum : SumSite sc (launch base a)
  aligned : (base + 86#64) &&& ~~~(1#64) = base + 86#64
  encode : ∀ {s}, Landing l msg (stack a) base .compress s →
    Effect l (stack a) (memory a) (memory s) → EncodeSite base sc s
  worker : ∀ {s}, Landing l msg (stack a) base .core s → Effect l (stack a) (memory a) (memory s) →
    BlsCoreVerify.RISCV64.Stages.SiteForVerify (l.core (stack a)) msg dst (coreBase base) sc g s
  loaded : ∀ {s}, Landing l msg (stack a) base .core s → Effect l (stack a) (memory a) (memory s) →
    BlsCoreVerify.RISCV64.Stages.AccessReady (coreBase base) sc s

theorem SiteForAggregate.setup (h : SiteForAggregate l msg dst base sc g a)
    (entry : Entry l msg dst base a) : Setup l msg dst base sc g a :=
  ⟨entry,h.sum,h.aligned,h.encode,h.worker,h.loaded⟩

#print axioms SiteForAggregate.setup

end Crypto.BlsFastVerify.RISCV64.Stages
