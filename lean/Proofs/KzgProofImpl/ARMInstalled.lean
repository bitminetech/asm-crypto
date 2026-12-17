import Proofs.KzgQuotientInDomain.ARMLocal
import Proofs.KzgEvaluate.ARMLocal

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


/-- Immutable code, constant tables and placement of the linked subroutines.
The parent supplies the data layout, permissions, live state and value invariants. -/
structure Installed (c : Context) : Prop where
  tables : BatchInverse.ARM64.Inversion.Constants c.frame c.inv c.entry
  apart : Inversion.Separate c.req c.inv
  aligned : c.base.toNat % 4 = 0
  code : (wrapper c.base).CodeLoaded c.entry.mem
  size : Literal c.req c.frame c.count
  countValue : (view c.entry).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  countRead : ∀ p, (Region.mk c.count 8).Contains p → c.entry.mem.canRead p 1 = true
  childCode : (BatchInverse.ARM64.wrapper c.child).CodeLoaded c.entry.mem
  addCode : (FrAdd.ARM64.program c.add).CodeLoaded c.entry.mem
  subCode : (FrSub.ARM64.program c.sub).CodeLoaded c.entry.mem
  mulCode : Frozen c.req (FrMul.ARM64.programRegion c.mul)
  domain : DomainImage c

theorem Installed.resources {c : Context} (im : Installed c) (alive : Live c.entry)
    (valid : c.req.Canonical (view c.entry))
    (layout : Layout c.req c.frame)
    (read : ∀ p, available c.req c.frame p → c.entry.mem.canRead p 1 = true)
    (write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → c.entry.mem.canWrite p 1 = true)
    : Resources c :=
  ⟨⟨layout,
    im.tables,
    im.apart,
    im.aligned,
    im.code,
    read,
    write,
    im.size,
    im.countValue,
    im.addition,
    im.subtraction,
    im.countRead,
    im.childCode,
    im.addCode,
    im.subCode⟩,
    alive,⟨valid,im.mulCode⟩,im.domain⟩

end Crypto.Kzg.Evaluate.ARM64

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


/-- Immutable code, constant tables and placement of the linked subroutines.
The parent supplies the data layout, permissions, live state and value invariants. -/
structure Installed (c : Context) : Prop where
  tables : BatchInverse.ARM64.Inversion.Constants c.frame c.inv c.entry
  apart : Inversion.Separate c.req c.inv
  aligned : c.base.toNat % 4 = 0
  code : (wrapper c.base).CodeLoaded c.entry.mem
  size : Literal c.req c.frame c.count
  countValue : (view c.entry).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  countRead : ∀ p, (Region.mk c.count 8).Contains p → c.entry.mem.canRead p 1 = true
  childCode : (BatchInverse.ARM64.wrapper c.child).CodeLoaded c.entry.mem
  addCode : (FrAdd.ARM64.program c.add).CodeLoaded c.entry.mem
  subCode : (FrSub.ARM64.program c.sub).CodeLoaded c.entry.mem
  mulCode : Frozen c.req (FrMul.ARM64.programRegion c.mul)
  domain : DomainImage c

theorem Installed.resources {c : Context} (im : Installed c) (alive : Live c.entry)
    (valid : c.req.Canonical (view c.entry))
    (layout : Layout c.req c.frame)
    (read : ∀ p, available c.req c.frame p → c.entry.mem.canRead p 1 = true)
    (write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → c.entry.mem.canWrite p 1 = true)
    : Resources c :=
  ⟨⟨layout,
    im.tables,
    im.apart,
    im.aligned,
    im.code,
    read,
    write,
    im.size,
    im.countValue,
    im.addition,
    im.subtraction,
    im.countRead,
    im.childCode,
    im.addCode,
    im.subCode⟩,
    alive,⟨valid,im.mulCode⟩,im.domain⟩

end Crypto.Kzg.QuotientInDomain.ARM64
