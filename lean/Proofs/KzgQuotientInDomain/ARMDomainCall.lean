import Proofs.KzgQuotientInDomain.ARMDomainImage

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ChaCha20.ARM64 (execute)

variable {c : Context} {s : State}
open Crypto.Kzg.Domain.Qualified.ARM64 (frame table scope)

theorem Dispatched.shared_valid (h : Dispatched c s) (im : DomainImage c) :
    ∀ r ∈ Crypto.Kzg.Domain.Qualified.ARM64.fixedRegions c.domain s, r.Valid := by
  rw [h.fixed]
  intro r hr
  exact (im.regions r hr).valid

theorem Dispatched.no_stack (h : Dispatched c s) (im : DomainImage c) :
    ∀ r ∈ Crypto.Kzg.Domain.Qualified.ARM64.fixedRegions c.domain s, (frame s).Disjoint r := by
  rw [h.fixed]
  intro r hr
  exact fun p hit => (im.regions r hr).away p ⟨h.frame_in p hit.1,hit.2⟩

theorem Dispatched.no_table (h : Dispatched c s) (im : DomainImage c) :
    ∀ r ∈ Crypto.Kzg.Domain.Qualified.ARM64.fixedRegions c.domain s, (table s).Disjoint r := by
  rw [h.fixed]
  intro r hr
  exact fun p hit => (im.regions r hr).frozen p (h.table_in p hit.1) hit.2

theorem Dispatched.qualified (h : Dispatched c s) (im : DomainImage c) :
    Crypto.Kzg.Domain.Qualified.ARM64.Invocation c.domain s := by
  have bytes := h.bytes im
  exact {
    pc := h.pc
    live := h.live
    rootsAlign := im.layout.rootsAlign
    returnAlign := by rw [h.ret]; exact im.resume
    enoughStack := h.space.1
    stackAlign := h.space.2
    tableAlign := by rw [h.first];exact h.active.ready.layout.aligned.2.2.2.1
    tableValid := by rw [h.table_eq];exact h.active.ready.layout.valid.roots
    fixedValid := h.shared_valid im
    stackTable := h.apart
    stackFixed := h.no_stack im
    tableFixed := h.no_table im
    stackRead := fun p hp => h.active.ready.read p (.inr (h.frame_in p hp))
    stackWrite := fun p hp => h.active.ready.write p (.inl (h.frame_in p hp))
    tableRead := fun p hp => h.active.ready.read p (.inl (.inr (h.table_in p hp)))
    tableWrite := fun p hp => h.active.ready.write p (.inr (h.table_in p hp))
    fixedRead := by
      rw [h.fixed]
      exact fun r hr p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read h.path p 1 (im.readable p ⟨r,hr,hp⟩)
    code := bytes.code
    rootsOrderAlignment := im.layout.rootsOrderAlignment
    reversalOrderAlignment := im.layout.reversalOrderAlignment
    reversalStrideAlignment := im.layout.reversalStrideAlignment
    rootsOrder := bytes.rootsOrder
    reversalOrder := bytes.reversalOrder
    reversalStride := bytes.reversalStride
    exponentBytes := bytes.exponentBytes
    oneBytes := bytes.oneBytes
    powerOneBytes := bytes.powerOneBytes
    radixBytes := bytes.radixBytes
    modulusBytes := bytes.modulusBytes
    inverseBytes := bytes.inverseBytes
  }

def Dispatched.call (h : Dispatched c s) (im : DomainImage c) : Crypto.Kzg.Domain.Qualified.ARM64.Call c.domain :=
  ⟨s,h.qualified im⟩

end Crypto.Kzg.QuotientInDomain.ARM64
