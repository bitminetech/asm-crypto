import Proofs.KzgQuotientInDomain.RISCVDomainGeometry

set_option autoImplicit false
namespace Crypto.Kzg.Domain.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.Baseline (Region BorrowScope AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Routine)
open Crypto.RISCV64.SailPort

structure StaticBytes (base : Addr) (s : CPU) : Prop where
  rootOrder : s.mem.read64 (inputAddress base riscvRootsOrderDelta) = 4096#64
  reverseOrder : s.mem.read64 (inputAddress base riscvReversalOrderDelta) = 4096#64
  reverseStride : s.mem.read64 (inputAddress base riscvReversalStrideDelta) = 32#64
  wrapperBytes : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s
  reversalBytes : Crypto.Poly1305.RISCV64.loaded Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s
  rootsBytes : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedCodeLoaded (rootsBase base) s.mem
  exponentBytes : ∀ i : Fin 4, s.mem.read64 (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.exponentAddress (rootsBase base) +
    BitVec.ofNat 64 (8 * i.val)) = Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.oneAddress (rootsBase base)) =
    Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.powerOnePool (rootsBase base)).base =
    Crypto.Kzg.FrInverse.oneWords
  radix : (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.multiplyPool (rootsBase base)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.multiplyPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

structure Placement (base : Addr) (s : CPU) : Prop where
  wrapperAlign : base.toNat % 2 = 0
  rootsAlign : (rootsBase base).toNat % 8 = 0
  inputAlign : (inputAddress base riscvRootsOrderDelta).toNat % 8 = 0
  orderAlign : (inputAddress base riscvReversalOrderDelta).toNat % 8 = 0
  strideAlign : (inputAddress base riscvReversalStrideDelta).toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  reversalValid : (reversalRegion base).Valid
  rootCodeValid : ∀ r : Routine, (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).Valid
  poolValid : ∀ r ∈ constants base s, r.Valid

end Crypto.Kzg.Domain.Qualified.RISCV64

namespace Crypto.Kzg.QuotientInDomain.RISCV64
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

open Crypto.Kzg.QuotientInDomain.Image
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

end Crypto.Kzg.QuotientInDomain.RISCV64
