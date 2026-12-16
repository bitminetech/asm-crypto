import Proofs.KzgQuotientInDomain.ARMDomainImage
import Proofs.KzgEvaluate.ARMDomainGeometry

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.ARM64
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

open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ChaCha20.ARM64 (execute)

variable {c : Context} {s : State}

/-- The code and literal pools are loaded on the fixed, shared bytes of the caller.
The image imposes no constraint on the incoming contents of the private stack or table. -/
structure DomainImage (c : Context) : Prop where
  layout : Crypto.Kzg.Domain.Qualified.ARM64.Placement c.domain
  regions : ∀ r ∈ c.regions, Fixed c r

  resume : c.resumePC.toNat % 4 = 0
  readable : ∀ p, c.imageCell p → c.entry.mem.canRead p 1 = true
  loaded : ∀ u : State, (∀ p, c.imageCell p → (view u).cells p = (view c.entry).cells p) →
    (∀ p, u.mem.perm p = c.entry.mem.perm p) →
    Crypto.Kzg.Domain.Qualified.ARM64.StaticBytes c.domain u

theorem DomainImage.staticStack (im : DomainImage c) (p : Address) (hit : c.imageCell p) :
    ¬c.frame.area.Contains p := by
  obtain ⟨r,hr,hp⟩ := hit
  exact fun inStack => (im.regions r hr).away p ⟨inStack,hp⟩

theorem DomainImage.staticWork (im : DomainImage c) (p : Address) (hit : c.imageCell p) :
    ¬c.req.writable p := by
  obtain ⟨r,hr,hp⟩ := hit
  exact fun w => (im.regions r hr).frozen p w hp

theorem Dispatched.bytes (h : Dispatched c s) (im : DomainImage c) :
    Crypto.Kzg.Domain.Qualified.ARM64.StaticBytes c.domain s :=
  im.loaded s (fun p hp => h.outside p (im.staticStack p hp)) h.path.keeps_permissions

end Crypto.Kzg.Evaluate.ARM64
