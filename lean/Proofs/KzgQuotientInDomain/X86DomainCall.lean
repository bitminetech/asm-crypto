import Proofs.KzgQuotientInDomain.X86DomainImage

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)


open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {c : Context} {s : Cpu}
open Crypto.Kzg.Domain.Qualified.X86_64 (frame table scope)

theorem Dispatched.shared_valid (h : Dispatched c s) (im : DomainImage c) :
    ∀ r ∈ Crypto.Kzg.Domain.Qualified.X86_64.fixedRegions c.profile c.domain s, r.Valid := by
  rw [h.fixed]
  intro r hr

  rcases List.mem_cons.mp hr with rfl | hr
  · exact h.active.ready.layout.good.extent 392 8 (by change 392+8 ≤ 520;decide)
  exact (im.regions r hr).valid

theorem Dispatched.no_stack (h : Dispatched c s) (im : DomainImage c) :
    ∀ r ∈ Crypto.Kzg.Domain.Qualified.X86_64.fixedRegions c.profile c.domain s, (frame s).Disjoint r := by
  rw [h.fixed]
  intro r hr

  rcases List.mem_cons.mp hr with rfl | hr
  · rw [h.frame_eq]
    exact h.active.ready.layout.good.separate 0 392 392 8 (by decide) (by change 392+8 ≤ 520;decide)
  exact fun p hit => (im.regions r hr).away p ⟨h.frame_in p hit.1,hit.2⟩

theorem Dispatched.no_table (h : Dispatched c s) (im : DomainImage c) :
    ∀ r ∈ Crypto.Kzg.Domain.Qualified.X86_64.fixedRegions c.profile c.domain s, (table s).Disjoint r := by
  rw [h.fixed]
  intro r hr

  rcases List.mem_cons.mp hr with rfl | hr
  · exact fun p hit => h.active.ready.layout.apart p (.inr (h.table_in p hit.1))
      (h.active.ready.layout.good.inside 392 8 (by change 392+8 ≤ 520;decide) p hit.2)
  exact fun p hit => (im.regions r hr).frozen p (h.table_in p hit.1) hit.2

theorem Dispatched.readable (h : Dispatched c s) (im : DomainImage c) (p : Address)
    (hp : (scope c.profile c.domain s).protected p) : canonical p = true ∧ c.domainAuth.readable p := by
  have perm : canonical p = true ∧ c.auth.readable p := by
    rcases hp with ⟨r,hr,hit⟩ | (stack|table)
    · rw [h.fixed] at hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact h.active.ready.read p (.inr (h.active.ready.layout.good.inside 392 8
          (by change 392+8 ≤ 520;decide) p hit))
      exact im.readable p ⟨r,hr,hit⟩
    · exact h.active.ready.read p (.inr (h.frame_in p stack))
    · exact h.active.ready.read p (.inl (.inr (h.table_in p table)))
  rw [h.scope_eq] at hp
  exact ⟨perm.1,perm.2,hp⟩

theorem Dispatched.writable (h : Dispatched c s) (p : Address)
    (hp : (scope c.profile c.domain s).exclusive p) : canonical p = true ∧ c.domainAuth.writable p := by
  have perm := h.active.ready.write p (Or.imp (h.frame_in p) (h.table_in p) hp)
  rw [h.scope_eq] at hp
  exact ⟨perm.1,perm.2,hp⟩

def Dispatched.qualified (h : Dispatched c s) (im : DomainImage c) :
    Crypto.Kzg.Domain.Qualified.X86_64.Invocation c.profile c.domain s := by
  have bytes := h.bytes im
  exact {
    authority := c.domainAuth
    pc := h.pc
    live := h.live
    stackSpace := h.space.1
    align := h.space.2
    destinationAligned := by rw [h.first];exact h.active.ready.layout.aligned.2.2.2.1
    rootsAligned := im.layout.rootsAligned
    inputAligned := im.layout.inputAligned
    orderAligned := im.layout.orderAligned
    strideAligned := im.layout.strideAligned
    rootOrder := bytes.rootOrder
    reverseOrder := bytes.reverseOrder
    reverseStride := bytes.reverseStride
    returnAddress := by rw [h.ret];exact im.resume
    fixedValid := h.shared_valid im
    tableValid := by rw [h.table_eq];exact h.active.ready.layout.valid.roots
    frameFixed := h.no_stack im
    tableFixed := h.no_table im
    frameTable := h.apart
    readable := h.readable im
    writable := h.writable
    permissions := by rw [h.scope_eq]; exact Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict_scoped _ _
    parentCode := bytes.parentCode
    parentExecute := im.layout.parentExecute
    reversalCode := bytes.reversalCode
    reversalExecute := im.layout.reversalExecute
    rootsCode := bytes.rootsCode
    rootsExecute := im.layout.rootsExecute
    multiplyCode := bytes.multiplyCode
    multiplyExecute := im.layout.multiplyExecute
    generator := bytes.generator
    radix := bytes.radix
    modulus := bytes.modulus
    inverse := bytes.inverse
    rootExponent := bytes.rootExponent
    tableOne := bytes.tableOne
    powerOne := bytes.powerOne
  }

def Dispatched.call (h : Dispatched c s) (im : DomainImage c) : Crypto.Kzg.Domain.Qualified.X86_64.Call c.profile c.domain :=
  ⟨s,h.qualified im⟩

end Crypto.Kzg.QuotientInDomain.X86_64
