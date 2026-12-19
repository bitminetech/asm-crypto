import Proofs.BlsFastVerify.X86Journey

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open X86
open Crypto.X86_64 (byteView)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : Cpu} {base : Val} {k : Stack} {fast : Bool}

open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Authority)
variable {auth right : Authority}

open Wrapper
set_option backward.isDefEq.respectTransparency true


open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}


open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastVerify.Image

/-- Permissions, executable images and component resources of the fast worker. -/
structure SiteForAggregate (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (auth : Authority) (g : Grant l.hash ctx top) (a : Cpu) : Prop where
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, (stack a).body + 200#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  push : ∀ p, DataByte ⟨true,(stack a).child,8⟩ p → canonical p = true ∧ auth.writable p
  output : ∀ p, DataByte ⟨true,l.valid,8⟩ p → canonical p = true ∧ auth.writable p
  failed : canonical (base+97#64) = true
  targets : ∀ site : CallSite, canonical (site.target hasADX base) = true
  code : CodeAuthority (bytes hasADX) base auth
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → loaded (bytes hasADX) base s
  sum : SumSite base hasADX auth (launch hasADX a)
  encode : ∀ {s}, Landing l msg (stack a) hasADX base .compress s →
    Effect l (stack a) (memory a) (memory s) → EncodeSite base hasADX auth s
  worker : ∀ {s}, Landing l msg (stack a) hasADX base .core s →
    Effect l (stack a) (memory a) (memory s) →
    BlsCoreVerify.X86_64.Stages.SiteForVerify (l.core (stack a)) msg dst (coreBase hasADX base) auth g s

theorem SiteForAggregate.setup (h : SiteForAggregate l msg dst base auth g a)
    (entry : Entry l msg dst base hasADX auth a) : Setup l msg dst base auth g a :=
  ⟨entry,h.sum,h.encode,h.worker⟩

#print axioms SiteForAggregate.setup

end Crypto.BlsFastVerify.X86_64.Stages
