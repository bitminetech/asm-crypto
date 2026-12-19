import Proofs.BlsFastVerify.ARMJourney

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

open Wrapper
set_option backward.isDefEq.respectTransparency true


open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}


open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastVerify.Image

/-- Permissions, executable images and component resources of the fast worker. -/
structure SiteForAggregate (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (g : Grant l.hash ctx top) (a : State) : Prop where
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  output : a.mem.canWrite l.valid 8 = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → (imageAt base .wrapper).CodeLoaded s.mem
  sum : SumSite base (launch a)
  encode : ∀ {s}, Landing l msg (stack a) base .compress s →
    Effect l (stack a) (memory a) (memory s) → EncodeSite base s
  worker : ∀ {s}, Landing l msg (stack a) base .core s →
    Effect l (stack a) (memory a) (memory s) →
    BlsCoreVerify.ARM64.Stages.SiteForVerify (l.core (stack a)) msg dst (coreBase base) g s

theorem SiteForAggregate.setup (h : SiteForAggregate l msg dst base g a)
    (entry : Entry l msg dst base a) : Setup l msg dst base g a :=
  ⟨entry,h.sum,h.encode,h.worker⟩

#print axioms SiteForAggregate.setup

end Crypto.BlsFastVerify.ARM64.Stages
