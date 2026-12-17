import Proofs.KzgQuotientInDomain.X86Scope
import Proofs.KzgEvaluate.X86Scope

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


/-- Immutable code, constant tables and placement of the linked subroutines.
The parent supplies the data layout, permissions, live state and value invariants. -/
structure Installed (c : Context) : Prop where
  tables : BatchInverse.X86_64.Inversion.Constants c.frame c.inv c.auth c.entry
  apart : Inversion.Separate c.req c.inv
  code : loaded (instructions c.adx) c.base c.entry
  rights : CodeAuthority (instructions c.adx) c.base c.auth
  pool : (Crypto.Kzg.FrMul.X86_64.poolRegion (BatchInverse.X86_64.Multiply.address c.inv)).base.toNat % 8 = 0
  size : Literal c.req c.frame c.count
  countValue : (view c.entry).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  childCode : loaded (BatchInverse.X86_64.instructions c.adx) c.child c.entry
  childRights : CodeAuthority (BatchInverse.X86_64.instructions c.adx) c.child c.auth
  countRead : ∀ p, (Region.mk c.count 8).Contains p → canonical p = true ∧ c.auth.readable p
  addCode : loaded FrAdd.x86Instructions c.add c.entry
  subCode : loaded FrSub.x86Instructions c.sub c.entry
  addRights : CodeAuthority FrAdd.x86Instructions c.add c.auth
  subRights : CodeAuthority FrSub.x86Instructions c.sub c.auth
  mulCode : Frozen c.req (FrMul.X86_64.codeRegion c.mul)
  target : ∀ k, canonical (receiver c.adx c.base k) = true
  resume : ∀ k, canonical (link c.base k) = true
  domain : DomainImage c
  separate : ∀ p, c.scope.exclusive p → ¬c.scope.shared p

theorem Installed.resources {c : Context} (im : Installed c) (alive : Live c.entry)
    (valid : c.req.Canonical (view c.entry))
    (layout : Layout c.req c.frame)
    (read : ∀ p, available c.req c.frame p → canonical p = true ∧ c.auth.readable p)
    (write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → canonical p = true ∧ c.auth.writable p)
    (link : Link c)
    (rights : Crypto.HMACSHA256.X86_64.ScopedAuthority c.scope c.auth)
    : Resources c :=
  ⟨⟨layout,
    im.tables,
    im.apart,
    im.code,
    im.rights,
    read,
    write,
    im.pool,
    im.size,
    im.countValue,
    im.addition,
    im.subtraction,
    im.childCode,
    im.childRights,
    im.countRead,
    im.addCode,
    im.subCode,
    im.addRights,
    im.subRights⟩,
    alive,⟨valid,im.mulCode,im.target,im.resume⟩,im.domain,link,rights,im.separate⟩

end Crypto.Kzg.Evaluate.X86_64

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


/-- Immutable code, constant tables and placement of the linked subroutines.
The parent supplies the data layout, permissions, live state and value invariants. -/
structure Installed (c : Context) : Prop where
  tables : BatchInverse.X86_64.Inversion.Constants c.frame c.inv c.auth c.entry
  apart : Inversion.Separate c.req c.inv
  code : loaded (instructions c.adx) c.base c.entry
  rights : CodeAuthority (instructions c.adx) c.base c.auth
  pool : (Crypto.Kzg.FrMul.X86_64.poolRegion (BatchInverse.X86_64.Multiply.address c.inv)).base.toNat % 8 = 0
  size : Literal c.req c.frame c.count
  countValue : (view c.entry).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  childCode : loaded (BatchInverse.X86_64.instructions c.adx) c.child c.entry
  childRights : CodeAuthority (BatchInverse.X86_64.instructions c.adx) c.child c.auth
  countRead : ∀ p, (Region.mk c.count 8).Contains p → canonical p = true ∧ c.auth.readable p
  addCode : loaded FrAdd.x86Instructions c.add c.entry
  subCode : loaded FrSub.x86Instructions c.sub c.entry
  addRights : CodeAuthority FrAdd.x86Instructions c.add c.auth
  subRights : CodeAuthority FrSub.x86Instructions c.sub c.auth
  mulCode : Frozen c.req (FrMul.X86_64.codeRegion c.mul)
  target : ∀ k, canonical (receiver c.adx c.base k) = true
  resume : ∀ k, canonical (link c.base k) = true
  domain : DomainImage c
  separate : ∀ p, c.scope.exclusive p → ¬c.scope.shared p

theorem Installed.resources {c : Context} (im : Installed c) (alive : Live c.entry)
    (valid : c.req.Canonical (view c.entry))
    (layout : Layout c.req c.frame)
    (read : ∀ p, available c.req c.frame p → canonical p = true ∧ c.auth.readable p)
    (write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → canonical p = true ∧ c.auth.writable p)
    (link : Link c)
    (rights : Crypto.HMACSHA256.X86_64.ScopedAuthority c.scope c.auth)
    : Resources c :=
  ⟨⟨layout,
    im.tables,
    im.apart,
    im.code,
    im.rights,
    read,
    write,
    im.pool,
    im.size,
    im.countValue,
    im.addition,
    im.subtraction,
    im.childCode,
    im.childRights,
    im.countRead,
    im.addCode,
    im.subCode,
    im.addRights,
    im.subRights⟩,
    alive,⟨valid,im.mulCode,im.target,im.resume⟩,im.domain,link,rights,im.separate⟩

end Crypto.Kzg.QuotientInDomain.X86_64
