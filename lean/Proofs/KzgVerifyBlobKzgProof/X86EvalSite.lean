import Proofs.KzgVerifyBlobKzgProof.X86EvalSerial

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.X86_64

open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
noncomputable def blobContext (_base : Address) (cpu : Cpu) (adx : Bool) (auth : Authority) : Context :=
  ⟨cpu,adx,auth⟩

structure BlobInstall (c : Context) (s : Cpu) : Prop where
  tables : BatchInverse.X86_64.Inversion.Constants c.frame c.inv c.auth s
  apart : Inversion.Separate c.req c.inv
  code : loaded (instructions c.adx) c.base s
  rights : CodeAuthority (instructions c.adx) c.base c.auth
  read : ∀ p, available c.req c.frame p → canonical p = true ∧ c.auth.readable p
  write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → canonical p = true ∧ c.auth.writable p
  pool : (Crypto.Kzg.FrMul.X86_64.poolRegion (BatchInverse.X86_64.Multiply.address c.inv)).base.toNat % 8 = 0
  size : Literal c.req c.frame c.count
  countValue : (view s).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  childCode : loaded (BatchInverse.X86_64.instructions c.adx) c.child s
  childRights : CodeAuthority (BatchInverse.X86_64.instructions c.adx) c.child c.auth
  countRead : ∀ p, (Region.mk c.count 8).Contains p → canonical p = true ∧ c.auth.readable p
  addCode : loaded FrAdd.x86Instructions c.add s
  subCode : loaded FrSub.x86Instructions c.sub s
  addRights : CodeAuthority FrAdd.x86Instructions c.add c.auth
  subRights : CodeAuthority FrSub.x86Instructions c.sub c.auth
  mulCode : Frozen c.req (FrMul.X86_64.codeRegion c.mul)
  target : ∀ k, canonical (receiver c.adx c.base k) = true
  resume : ∀ k, canonical (link c.base k) = true

theorem BlobInstall.ready {c : Context} (h : BlobInstall c c.entry) (a : Layout c.req c.frame) :
    Ready c c.entry := ⟨a,h.tables,h.apart,h.code,h.rights,h.read,h.write,h.pool,h.size,h.countValue,h.addition,h.subtraction,h.childCode,h.childRights,h.countRead,h.addCode,h.subCode,h.addRights,h.subRights⟩

theorem BlobInstall.inputs {c : Context} (h : BlobInstall c c.entry)
    (a : c.req.Canonical (view c.entry)) : Inputs c := ⟨a,h.mulCode,h.target,h.resume⟩

structure BlobEvalSite (base : Address) (cpu : Cpu) (adx : Bool) (auth : Authority) : Prop where
  install : BlobInstall (blobContext base cpu adx auth) (blobContext base cpu adx auth).entry
  domain : DomainImage (blobContext base cpu adx auth)
  link : Link (blobContext base cpu adx auth)
  rights : ScopedAuthority (blobContext base cpu adx auth).scope (blobContext base cpu adx auth).auth
  separate : ∀ p, (blobContext base cpu adx auth).scope.exclusive p → ¬(blobContext base cpu adx auth).scope.shared p

#print axioms BlobInstall.ready
#print axioms BlobInstall.inputs

end Crypto.Kzg.Evaluate.X86_64
