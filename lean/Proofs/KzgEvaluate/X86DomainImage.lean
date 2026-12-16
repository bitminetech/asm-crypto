import Proofs.KzgQuotientInDomain.X86DomainImage
import Proofs.KzgEvaluate.X86DomainGeometry

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.X86_64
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


open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {c : Context} {s : Cpu}

def Context.domainScope (c : Context) : BorrowScope where
  shared p := ∃ r ∈ linkSlot c.entry :: c.regions, r.Contains p
  exclusive p := (c.frame.part 0 392).Contains p ∨ c.req.roots.Contains p

def Context.domainAuth (c : Context) := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict c.auth c.domainScope

theorem Dispatched.scope_eq (h : Dispatched c s) :
    Crypto.Kzg.Domain.Qualified.X86_64.scope c.profile c.domain s = c.domainScope := by
  unfold Crypto.Kzg.Domain.Qualified.X86_64.scope Context.domainScope
  rw [h.fixed,h.frame_eq,h.table_eq]

/-- The code and literal pools are loaded on the fixed, shared bytes of the caller.
The image imposes no constraint on the incoming contents of the private stack or table. -/
structure DomainImage (c : Context) : Prop where
  layout : Crypto.Kzg.Domain.Qualified.X86_64.Placement c.profile c.domain c.domainAuth
  regions : ∀ r ∈ c.regions, Fixed c r

  execute : canonical c.domain = true
  resume : canonical c.resumePC = true
  readable : ∀ p, c.imageCell p → canonical p = true ∧ c.auth.readable p
  loaded : ∀ u : Cpu, (∀ p, c.imageCell p → (view u).cells p = (view c.entry).cells p) →
    Crypto.Kzg.Domain.Qualified.X86_64.StaticBytes c.profile c.domain u

theorem DomainImage.staticStack (im : DomainImage c) (p : Address) (hit : c.imageCell p) :
    ¬c.frame.area.Contains p := by
  obtain ⟨r,hr,hp⟩ := hit
  exact fun inStack => (im.regions r hr).away p ⟨inStack,hp⟩

theorem DomainImage.staticWork (im : DomainImage c) (p : Address) (hit : c.imageCell p) :
    ¬c.req.writable p := by
  obtain ⟨r,hr,hp⟩ := hit
  exact fun w => (im.regions r hr).frozen p w hp

theorem Dispatched.bytes (h : Dispatched c s) (im : DomainImage c) :
    Crypto.Kzg.Domain.Qualified.X86_64.StaticBytes c.profile c.domain s :=
  im.loaded s (fun p hp => h.outside p (im.staticStack p hp))

end Crypto.Kzg.Evaluate.X86_64
