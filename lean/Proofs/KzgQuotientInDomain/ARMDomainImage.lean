import Proofs.KzgQuotientInDomain.ARMDomainGeometry

set_option autoImplicit false
namespace Crypto.Kzg.Domain.Qualified.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_write codeLoaded_of_cells codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)


structure StaticBytes (base : Word) (s : State) : Prop where
  code : ∀ tag, (imageAt base tag).CodeLoaded s.mem
  rootsOrder : s.mem.read64 (input base arm64RootsOrderDelta).base = 4096
  reversalOrder : s.mem.read64 (input base arm64ReversalOrderDelta).base = 4096
  reversalStride : s.mem.read64 (input base arm64ReversalStrideDelta).base = 32
  exponentBytes : ∀ i : Fin 4,
    s.mem.read64 (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.exponentAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  oneBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.rootOne (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrPow.ARM64.oneRegion (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.powerBase (rootsBase base))).base =
    Crypto.Kzg.FrInverse.oneWords
  radixBytes : (readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulusBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base = Crypto.Kzg.FrSub.modulusWords
  inverseBytes : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

structure Placement (base : Word) : Prop where
  rootsAlign : (rootsBase base).toNat % 8 = 0
  rootsOrderAlignment : (input base arm64RootsOrderDelta).base.toNat % 8 = 0
  reversalOrderAlignment : (input base arm64ReversalOrderDelta).base.toNat % 8 = 0
  reversalStrideAlignment : (input base arm64ReversalStrideDelta).base.toNat % 8 = 0

end Crypto.Kzg.Domain.Qualified.ARM64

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

end Crypto.Kzg.QuotientInDomain.ARM64
