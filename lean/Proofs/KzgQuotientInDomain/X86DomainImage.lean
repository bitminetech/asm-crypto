import Proofs.KzgQuotientInDomain.X86DomainGeometry

set_option autoImplicit false
namespace Crypto.Kzg.Domain.Qualified.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (Wrapper linkArea restrict)

structure StaticBytes (profile : Profile) (base : Val) (s : Cpu) : Prop where
  rootOrder : s.mem.readSize .q (inputAddress base x86RootsOrderDelta) = 4096#64
  reverseOrder : s.mem.readSize .q (orderRegion profile base).base = 4096#64
  reverseStride : s.mem.readSize .q (strideRegion profile base).base = 32#64
  parentCode : loaded profile.bytes base s
  reversalCode : loaded Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) s
  rootsCode : ∀ r : Wrapper, loaded r.bytes (r.address (rootsBase base)) s
  multiplyCode : Crypto.Kzg.FrMul.X86_64.loaded (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) s
  generator : s.mem.readSize .q (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.generatorLiteral (rootsBase base)).base = 7#64
  radix : (Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.FrFromU64.X86_64.radixRegion (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fromU64Base (rootsBase base))).base).value =
    Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants s
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base))) = Crypto.Kzg.FrSub.modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord s (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  rootExponent : ∀ i : Fin 4, s.mem.readSize .q
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.poolAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
    Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableOnePool (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem (Crypto.Kzg.FrPow.X86_64.linkedOne
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.powerBase (rootsBase base))).base = Crypto.Kzg.FrInverse.oneWords

structure Placement (profile : Profile) (base : Val) (authority : Authority) : Prop where
  rootsAligned : (rootsBase base).toNat % 8 = 0
  inputAligned : (inputAddress base x86RootsOrderDelta).toNat % 8 = 0
  orderAligned : (orderRegion profile base).base.toNat % 8 = 0
  strideAligned : (strideRegion profile base).base.toNat % 8 = 0
  parentExecute : CodeAuthority profile.bytes base authority
  reversalExecute : CodeAuthority Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) authority
  rootsExecute : ∀ r : Wrapper, CodeAuthority r.bytes (r.address (rootsBase base)) authority
  multiplyExecute : CodeAuthority Crypto.Kzg.FrMul.x86Instructions
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) authority

end Crypto.Kzg.Domain.Qualified.X86_64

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

end Crypto.Kzg.QuotientInDomain.X86_64
