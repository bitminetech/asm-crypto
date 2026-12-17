import Proofs.KzgProofImpl.ARMBack
import Proofs.KzgDomain.Qualified.ARMEqual

namespace Crypto.Kzg.Domain.Qualified.ARM64
open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_write codeLoaded_of_cells codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
structure StaticMap (base : Word) (s : State) : Prop where
  rootsAlign : (rootsBase base).toNat % 8 = 0
  fixedValid : ∀ r ∈ fixedRegions base s, r.Valid
  stackFixed : ∀ r ∈ fixedRegions base s, (frame s).Disjoint r
  tableFixed : ∀ r ∈ fixedRegions base s, (table s).Disjoint r
  fixedRead : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → s.mem.canRead p 1 = true
  code : ∀ tag, (imageAt base tag).CodeLoaded s.mem
  rootsOrderAlignment : (input base arm64RootsOrderDelta).base.toNat % 8 = 0
  reversalOrderAlignment : (input base arm64ReversalOrderDelta).base.toNat % 8 = 0
  reversalStrideAlignment : (input base arm64ReversalStrideDelta).base.toNat % 8 = 0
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
end Crypto.Kzg.Domain.Qualified.ARM64

namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack Scratch)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.Domain.Qualified.ARM64 (table frame StaticMap Invocation)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {c : Context} {s u : State} {es : List (InstructionObservation)}

theorem Transit.table_eq (a : Transit c .domain s u es) : table u = c.req.roots := by
  unfold table
  rw [a.domain_request]
  change (⟨c.req.work,131072⟩ : Region) = ⟨c.req.work + 0#64,131072⟩
  rw [BitVec.add_zero]

theorem Transit.domain_child (a : Transit c .domain s u es) : Scratch c.frame (frame u) := by
  have h := a.push.active.ready.layout.good
  rw [frame,stackRegion,a.push.stack]
  exact h.slice (below := 464) (size := 464) (by decide) (by change 464 ≤ 1520;decide)

theorem Transit.domain_admit (a : Transit c .domain s u es)
    (aligned : (Edge.link c.base .domain).toNat % 4 = 0)
    (im : StaticMap (Edge.receiver c.base .domain) u) :
    Invocation (Edge.receiver c.base .domain) u := by
  have h := a.push.active.ready
  have l := h.layout
  have root (p) (pin : (table u).Contains p) : c.req.scratch.Contains p :=
    l.valid.roots_inside _ (a.table_eq ▸ pin)
  have stack (p) (pin : (frame u).Contains p) := l.child p (a.domain_child.inside p pin)
  have apart : (frame u).Disjoint (table u) :=
    fun p hit => l.apart p (.inr (.inl (root p hit.2))) (stack p hit.1)
  have align : (u.readReg64 .x0).toNat % 8 = 0 := by rw [a.domain_request];exact l.aligned.scratch
  have valid : (table u).Valid := a.table_eq.symm ▸ l.valid.roots
  have sz := l.good.low_room
  have room : 464 ≤ (u.sp).toNat := by
    rw [a.push.stack];exact Nat.le_trans (by change 464 ≤ 1520;decide) sz
  have stackAlign : (u.sp).toNat % 16 = 0 := a.push.stack.symm ▸ l.stack
  exact {
    pc := a.push.pc
    live := a.push.live
    rootsAlign := im.rootsAlign
    returnAlign := by rw [a.push.ret];exact aligned
    enoughStack := room
    stackAlign := stackAlign
    tableAlign := align
    tableValid := valid
    fixedValid := im.fixedValid
    stackTable := apart
    stackFixed := im.stackFixed
    tableFixed := im.tableFixed
    stackRead := fun p hp => h.read p (.inr (stack p hp))
    stackWrite := fun p hp => h.write p (.inl (stack p hp))
    tableRead := fun p hp => h.read p (.inl (.inr (.inl (root p hp))))
    tableWrite := fun p hp => h.write p (.inr (.inl (root p hp)))
    fixedRead := im.fixedRead
    code := im.code
    rootsOrderAlignment := im.rootsOrderAlignment
    reversalOrderAlignment := im.reversalOrderAlignment
    reversalStrideAlignment := im.reversalStrideAlignment
    rootsOrder := im.rootsOrder
    reversalOrder := im.reversalOrder
    reversalStride := im.reversalStride
    exponentBytes := im.exponentBytes
    oneBytes := im.oneBytes
    powerOneBytes := im.powerOneBytes
    radixBytes := im.radixBytes
    modulusBytes := im.modulusBytes
    inverseBytes := im.inverseBytes
  }

end Crypto.Kzg.ProofImpl.ARM64
