import Proofs.KzgQuotientInDomain.RISCVScope
import Proofs.KzgEvaluate.RISCVScope

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


/-- Immutable code, constant tables and placement of the linked subroutines.
The parent supplies the data layout, permissions, live state and value invariants. -/
structure Installed (c : Context) : Prop where
  tables : BatchInverse.RISCV64.Inversion.Constants c.frame c.inv c.entry
  apart : Inversion.Separate c.req c.inv
  code : Loaded (images c.base) c.entry.mem
  exec : CodeGrants Image.riscvInstructions c.base c.entry
  invExec : CodeGrants Crypto.Kzg.FrInverse.Qualified.riscvPrefix c.inv c.entry
  suffix : ∀ i : Fin 2, c.entry.mem.read8 (BatchInverse.RISCV64.Multiply.address c.inv + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec
  size : Literal c.req c.frame c.count
  countValue : (view c.entry).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  countRead : ∀ p, (Region.mk c.count 8).Contains p → c.entry.mem.canRead p 1 = true
  addExec : c.entry.mem.canExec c.add (addRegion c).bytes = true
  addSuffix : ∀ i : Fin 2, c.entry.mem.read8 (c.add + BitVec.ofNat 64 (byteLength FrAdd.riscvInstructions + i.val)) =
    FrAdd.riscvFetchSuffix[i.val]!.toBitVec
  subExec : c.entry.mem.canExec c.sub (subRegion c).bytes = true
  subSuffix : ∀ i : Fin 2, c.entry.mem.read8 (c.sub + BitVec.ofNat 64 (byteLength FrSub.riscvInstructions + i.val)) =
    FrSub.riscvFetchSuffix[i.val]!.toBitVec
  batchExec : CodeGrants BatchInverse.Image.riscvInstructions c.child c.entry

theorem Installed.resources {c : Context} (im : Installed c) (alive : Live c.entry)
    (valid : c.req.Canonical (view c.entry))
    (layout : Layout c.req c.frame)
    (read : ∀ p, available c.req c.frame p → c.entry.mem.canRead p 1 = true)
    (write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → c.entry.mem.canWrite p 1 = true)
    (link : Link c)
    : Resources c :=
  ⟨⟨layout,
    im.tables,
    im.apart,
    im.code,
    im.exec,
    im.invExec,
    read,
    write,
    im.suffix,
    im.size,
    im.countValue,
    im.addition,
    im.subtraction,
    im.countRead,
    im.addExec,
    im.addSuffix,
    im.subExec,
    im.subSuffix,
    im.batchExec⟩,
    alive,⟨valid⟩,link⟩

end Crypto.Kzg.Evaluate.RISCV64

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


/-- Immutable code, constant tables and placement of the linked subroutines.
The parent supplies the data layout, permissions, live state and value invariants. -/
structure Installed (c : Context) : Prop where
  tables : BatchInverse.RISCV64.Inversion.Constants c.frame c.inv c.entry
  apart : Inversion.Separate c.req c.inv
  code : Loaded (images c.base) c.entry.mem
  exec : CodeGrants Image.riscvInstructions c.base c.entry
  invExec : CodeGrants Crypto.Kzg.FrInverse.Qualified.riscvPrefix c.inv c.entry
  suffix : ∀ i : Fin 2, c.entry.mem.read8 (BatchInverse.RISCV64.Multiply.address c.inv + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec
  size : Literal c.req c.frame c.count
  countValue : (view c.entry).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  countRead : ∀ p, (Region.mk c.count 8).Contains p → c.entry.mem.canRead p 1 = true
  addExec : c.entry.mem.canExec c.add (addRegion c).bytes = true
  addSuffix : ∀ i : Fin 2, c.entry.mem.read8 (c.add + BitVec.ofNat 64 (byteLength FrAdd.riscvInstructions + i.val)) =
    FrAdd.riscvFetchSuffix[i.val]!.toBitVec
  subExec : c.entry.mem.canExec c.sub (subRegion c).bytes = true
  subSuffix : ∀ i : Fin 2, c.entry.mem.read8 (c.sub + BitVec.ofNat 64 (byteLength FrSub.riscvInstructions + i.val)) =
    FrSub.riscvFetchSuffix[i.val]!.toBitVec
  batchExec : CodeGrants BatchInverse.Image.riscvInstructions c.child c.entry

theorem Installed.resources {c : Context} (im : Installed c) (alive : Live c.entry)
    (valid : c.req.Canonical (view c.entry))
    (layout : Layout c.req c.frame)
    (read : ∀ p, available c.req c.frame p → c.entry.mem.canRead p 1 = true)
    (write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → c.entry.mem.canWrite p 1 = true)
    (link : Link c)
    : Resources c :=
  ⟨⟨layout,
    im.tables,
    im.apart,
    im.code,
    im.exec,
    im.invExec,
    read,
    write,
    im.suffix,
    im.size,
    im.countValue,
    im.addition,
    im.subtraction,
    im.countRead,
    im.addExec,
    im.addSuffix,
    im.subExec,
    im.subSuffix,
    im.batchExec⟩,
    alive,⟨valid⟩,link⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
