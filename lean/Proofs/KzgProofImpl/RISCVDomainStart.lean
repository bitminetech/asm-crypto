import Proofs.KzgProofImpl.RISCVBack
import Proofs.KzgDomain.Qualified.RISCVEqual

namespace Crypto.Kzg.Domain.Qualified.RISCV64
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.Baseline (Region BorrowScope AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Routine)
open Crypto.RISCV64.SailPort
structure StaticMap (base : Addr) (s : CPU) : Prop where
  wrapperAlign : base.toNat % 2 = 0
  rootsAlign : (rootsBase base).toNat % 8 = 0
  inputAlign : (inputAddress base riscvRootsOrderDelta).toNat % 8 = 0
  orderAlign : (inputAddress base riscvReversalOrderDelta).toNat % 8 = 0
  strideAlign : (inputAddress base riscvReversalStrideDelta).toNat % 8 = 0
  rootOrder : s.mem.read64 (inputAddress base riscvRootsOrderDelta) = 4096#64
  reverseOrder : s.mem.read64 (inputAddress base riscvReversalOrderDelta) = 4096#64
  reverseStride : s.mem.read64 (inputAddress base riscvReversalStrideDelta) = 32#64
  codeValid : (codeRegion base).Valid
  reversalValid : (reversalRegion base).Valid
  rootCodeValid : ∀ r : Routine, (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).Valid
  poolValid : ∀ r ∈ constants base s, r.Valid
  stackFixed : ∀ p, (frame s).Contains p → ¬fixedRegion base s p
  tableFixed : ∀ p, (table s).Contains p → ¬fixedRegion base s p
  poolRead : ∀ r ∈ constants base s, ∀ p, r.Contains p →
    s.mem.canRead p 1 = true
  wrapperBytes : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s
  reversalBytes : Crypto.Poly1305.RISCV64.loaded Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s
  rootsBytes : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedCodeLoaded (rootsBase base) s.mem
  wrapperExec : s.mem.canExec base (codeRegion base).bytes = true
  reversalExec : s.mem.canExec (reversalBase base) (reversalRegion base).bytes = true
  rootExec : ∀ r : Routine,
    s.mem.canExec (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).base
      (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).bytes = true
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
end Crypto.Kzg.Domain.Qualified.RISCV64

namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack Scratch)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.Domain.Qualified.RISCV64 (table frame StaticMap Invocation)
open Crypto.RISCV64 (CPU Access)
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {c : Context} {s u : CPU} {es : List (List Access)}

theorem Transit.table_eq (a : Transit c .domain s u es) : table u = c.req.roots := by
  unfold table
  rw [a.domain_request]
  change (⟨c.req.work,131072⟩ : Region) = ⟨c.req.work + 0#64,131072⟩
  rw [BitVec.add_zero]

theorem Transit.domain_child (a : Transit c .domain s u es) : Scratch c.frame (frame u) := by
  have h := a.push.active.ready.layout.good
  rw [frame,stackRegion,a.push.stack]
  exact h.slice (below := 592) (size := 592) (by decide) (by change 592 ≤ 1616;decide)

theorem Transit.domain_admit (a : Transit c .domain s u es)
    (aligned : (Edge.link c.base .domain).toNat % 2 = 0)
    (im : StaticMap (Edge.receiver c.base .domain) u) :
    Invocation (Edge.receiver c.base .domain) u := by
  have h := a.push.active.ready
  have l := h.layout
  have root (p) (pin : (table u).Contains p) : c.req.scratch.Contains p :=
    l.valid.roots_inside _ (a.table_eq ▸ pin)
  have stack (p) (pin : (frame u).Contains p) := l.child p (a.domain_child.inside p pin)
  have apart : (frame u).Disjoint (table u) :=
    fun p hit => l.apart p (.inr (.inl (root p hit.2))) (stack p hit.1)
  have align : (u.reg 10#5).toNat % 8 = 0 := by rw [a.domain_request];exact l.aligned.scratch
  have valid : (table u).Valid := a.table_eq.symm ▸ l.valid.roots
  have sz := l.good.low_room
  have room : 592 ≤ (u.reg 2#5).toNat := by
    rw [a.push.stack];exact Nat.le_trans (by change 592 ≤ 1616;decide) sz
  have stackAlign : (u.reg 2#5).toNat % 16 = 0 := a.push.stack.symm ▸ l.stack
  exact {
    pc := a.push.pc
    wrapperAlign := im.wrapperAlign
    enoughStack := room
    stackAlign := stackAlign
    returnAlign := by rw [a.push.ret];exact aligned
    tableAlign := align
    rootsAlign := im.rootsAlign
    inputAlign := im.inputAlign
    orderAlign := im.orderAlign
    strideAlign := im.strideAlign
    rootOrder := im.rootOrder
    reverseOrder := im.reverseOrder
    reverseStride := im.reverseStride
    tableValid := valid
    codeValid := im.codeValid
    reversalValid := im.reversalValid
    rootCodeValid := im.rootCodeValid
    poolValid := im.poolValid
    stackTable := apart
    stackFixed := im.stackFixed
    tableFixed := im.tableFixed
    stackRead := fun p hp => h.read p (.inr (stack p hp))
    stackWrite := fun p hp => h.write p (.inl (stack p hp))
    tableRead := fun p hp => h.read p (.inl (.inr (.inl (root p hp))))
    tableWrite := fun p hp => h.write p (.inr (.inl (root p hp)))
    poolRead := im.poolRead
    wrapperBytes := im.wrapperBytes
    reversalBytes := im.reversalBytes
    rootsBytes := im.rootsBytes
    wrapperExec := im.wrapperExec
    reversalExec := im.reversalExec
    rootExec := im.rootExec
    exponentBytes := im.exponentBytes
    tableOne := im.tableOne
    powerOne := im.powerOne
    radix := im.radix
    modulus := im.modulus
    inverse := im.inverse
  }

end Crypto.Kzg.ProofImpl.RISCV64
