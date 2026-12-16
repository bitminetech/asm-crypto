import Proofs.KzgQuotientInDomain.RISCVDomainImage
import Proofs.KzgEvaluate.RISCVDomainGeometry

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.RISCV64 (call_effect)

variable {c : Context} {s : CPU}

/-- The code and literal pools are loaded on the fixed, shared bytes of the caller.
The image imposes no constraint on the incoming contents of the private stack or table. -/
structure DomainImage (c : Context) : Prop where
  layout : Crypto.Kzg.Domain.Qualified.RISCV64.Placement c.domain c.entry

  resume : c.resumePC.toNat % 2 = 0
  staticStack : ∀ p, c.imageCell p → ¬c.frame.area.Contains p
  staticWork : ∀ p, c.imageCell p → ¬c.req.writable p
  poolRead : ∀ r ∈ Crypto.Kzg.Domain.Qualified.RISCV64.constants c.domain c.entry, ∀ p, r.Contains p →
    c.entry.mem.canRead p 1 = true
  wrapperExec : c.entry.mem.canExec c.domain (Crypto.Kzg.Domain.Qualified.RISCV64.codeRegion c.domain).bytes = true
  reversalExec : c.entry.mem.canExec (Crypto.Kzg.Domain.Qualified.RISCV64.reversalBase c.domain) (Crypto.Kzg.Domain.Qualified.RISCV64.reversalRegion c.domain).bytes = true
  rootExec : ∀ r : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Routine,
    c.entry.mem.canExec (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (Crypto.Kzg.Domain.Qualified.RISCV64.rootsBase c.domain) r).base
      (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (Crypto.Kzg.Domain.Qualified.RISCV64.rootsBase c.domain) r).bytes = true
  loaded : ∀ u : CPU, (∀ p, c.imageCell p → (view u).cells p = (view c.entry).cells p) →
    Crypto.Kzg.Domain.Qualified.RISCV64.StaticBytes c.domain u

theorem Dispatched.bytes (h : Dispatched c s) (im : DomainImage c) :
    Crypto.Kzg.Domain.Qualified.RISCV64.StaticBytes c.domain s :=
  im.loaded s (fun p hp => h.outside p (im.staticStack p hp))

end Crypto.Kzg.Evaluate.RISCV64
