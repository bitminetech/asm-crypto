import Proofs.KzgProofImpl.X86Back
import Proofs.KzgDomain.Qualified.X86Equal

namespace Crypto.Kzg.Domain.Qualified.X86_64
open X86
open Crypto.X86_64 (Event)
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (Wrapper linkArea restrict)

open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (restrict_scoped)
def limited (a : Authority) (profile : Profile) (base : Val) (s : Cpu) := restrict a (scope profile base s)
structure StaticMap (authority : Authority) (profile : Profile) (base : Val) (s : Cpu) : Prop where
  rootsAligned : (rootsBase base).toNat % 8 = 0
  inputAligned : (inputAddress base x86RootsOrderDelta).toNat % 8 = 0
  orderAligned : (orderRegion profile base).base.toNat % 8 = 0
  strideAligned : (strideRegion profile base).base.toNat % 8 = 0
  rootOrder : s.mem.readSize .q (inputAddress base x86RootsOrderDelta) = 4096#64
  reverseOrder : s.mem.readSize .q (orderRegion profile base).base = 4096#64
  reverseStride : s.mem.readSize .q (strideRegion profile base).base = 32#64
  fixedValid : ∀ r ∈ (fixedRegions profile base s).tail, r.Valid
  frameFixed : ∀ r ∈ (fixedRegions profile base s).tail, (frame s).Disjoint r
  tableFixed : ∀ r ∈ (fixedRegions profile base s).tail, (table s).Disjoint r
  parentCode : loaded profile.bytes base s
  parentExecute : CodeAuthority profile.bytes base (limited authority profile base s)
  reversalCode : loaded Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) s
  reversalExecute : CodeAuthority Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) (limited authority profile base s)
  rootsCode : ∀ r : Wrapper, loaded r.bytes (r.address (rootsBase base)) s
  rootsExecute : ∀ r : Wrapper, CodeAuthority r.bytes (r.address (rootsBase base)) (limited authority profile base s)
  multiplyCode : Crypto.Kzg.FrMul.X86_64.loaded (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) s
  multiplyExecute : CodeAuthority Crypto.Kzg.FrMul.x86Instructions
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) (limited authority profile base s)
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
  constants : ∀ r ∈ (fixedRegions profile base s).tail, ∀ p, r.Contains p →
    canonical p = true ∧ authority.readable p
end Crypto.Kzg.Domain.Qualified.X86_64

namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack Scratch)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.Domain.Qualified.X86_64 (table frame StaticMap Invocation incoming Profile)
open X86
open Crypto.X86_64 (Event)
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {c : Context} {s u : Cpu} {es : List (Event)}
def Context.profile (c : Context) : Profile := if c.adx then .sha else .baseline

theorem Transit.table_eq (a : Transit c .domain s u es) : table u = c.req.roots := by
  unfold table
  rw [a.domain_request]
  change (⟨c.req.work,131072⟩ : Region) = ⟨c.req.work + 0#64,131072⟩
  rw [BitVec.add_zero]

theorem Transit.domain_child (a : Transit c .domain s u es) : Scratch c.frame (frame u) := by
  have h := a.push.active.ready.layout.good
  rw [frame,stackRegion,a.push.stack,BitVec.sub_sub]
  exact h.slice (below := 400) (size := 392) (by decide) (by change 400 ≤ 1488;decide)

theorem Transit.incoming_eq (a : Transit c .domain s u es) :
    incoming u = c.frame.part 1480 8 := by
  rw [incoming,a.push.stack]
  exact (link_eq c.entry).symm

theorem Transit.domain_region (a : Transit c .domain s u es) :
    frame u = c.frame.part 1088 392 := by
  rw [frame,stackRegion,a.push.stack,BitVec.sub_sub]
  unfold Stack.part Stack.area stackRegion Crypto.HMACSHA256.regionSlice
  simp only [Context.frame,layoutAt,Stack.bytes,Stack.low,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

noncomputable def Transit.domain_admit (a : Transit c .domain s u es)
    (aligned : canonical (Edge.link c.base .domain) = true)
    (im : StaticMap c.auth c.profile (Edge.receiver c.adx c.base .domain) u) :
    Invocation c.profile (Edge.receiver c.adx c.base .domain) u := by
  have h := a.push.active.ready
  have l := h.layout
  have root (p) (pin : (table u).Contains p) : c.req.scratch.Contains p :=
    l.valid.roots_inside _ (a.table_eq ▸ pin)
  have stack (p) (pin : (frame u).Contains p) := l.child p (a.domain_child.inside p pin)
  have apart : (frame u).Disjoint (table u) :=
    fun p hit => l.apart p (.inr (.inl (root p hit.2))) (stack p hit.1)
  have align : (u.regs.get .rdi).toNat % 8 = 0 := by rw [a.domain_request];exact l.aligned.scratch
  have valid : (table u).Valid := a.table_eq.symm ▸ l.valid.roots
  have sz := l.good.low_room
  have foot := l.good.link (by change 8 ≤ 1488;decide)
  have pin (p) (hp : (incoming u).Contains p) := l.child p (foot.inside p (by rw [incoming,a.push.stack] at hp;exact hp))
  have vi : (incoming u).Valid := by rw [incoming,a.push.stack];exact foot.valid
  have fi : (frame u).Disjoint (incoming u) := by
    rw [a.domain_region,a.incoming_eq]
    exact l.good.separate 1088 392 1480 8 (by decide) (by change 1480+8 ≤ 1544;decide)
  have ti : (table u).Disjoint (incoming u) :=
    fun p hp => l.apart p (.inr (.inl (root p hp.1))) (pin p hp.2)
  have rwOK (p) (hp : (frame u).Contains p ∨ (table u).Contains p) :
      available c.req c.frame p ∧ (c.frame.area.Contains p ∨ c.req.writable p) := by
    rcases hp with x|x
    · exact ⟨.inr (stack p x),.inl (stack p x)⟩
    · exact ⟨.inl (.inr (.inl (root p x))),.inr (.inl (root p x))⟩
  have stackInfo : 392 ≤ (u.regs.get .rsp).toNat ∧ (u.regs.get .rsp).toNat % 16 = 8 := by
    rw [a.push.stack]
    change 1488 ≤ c.frame.low.toNat at sz
    have al := l.stack
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  let auth := Domain.Qualified.X86_64.limited c.auth c.profile (Edge.receiver c.adx c.base .domain) u
  exact {
    authority := auth
    pc := a.push.pc
    live := a.push.live
    stackSpace := stackInfo.1
    align := stackInfo.2
    destinationAligned := align
    rootsAligned := im.rootsAligned
    inputAligned := im.inputAligned
    orderAligned := im.orderAligned
    strideAligned := im.strideAligned
    rootOrder := im.rootOrder
    reverseOrder := im.reverseOrder
    reverseStride := im.reverseStride
    returnAddress := by rw [a.push.ret];exact aligned
    fixedValid := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|rest
      · exact vi
      · exact im.fixedValid r rest
    tableValid := valid
    frameFixed := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|rest
      · exact fi
      · exact im.frameFixed r rest
    tableFixed := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|rest
      · exact ti
      · exact im.tableFixed r rest
    frameTable := apart
    readable := by
      intro p hp
      suffices canonical p = true ∧ c.auth.readable p from ⟨this.1,this.2,hp⟩
      rcases hp with ⟨r,hr,x⟩|x
      · rcases List.mem_cons.mp hr with rfl|rest
        · exact h.read p (.inr (pin p x))
        · exact im.constants r rest p x
      · exact h.read p (rwOK p x).1
    writable := by
      intro p hp
      have m := h.write p (rwOK p hp).2
      exact ⟨m.1,m.2,hp⟩
    permissions := RootsOfUnity.Qualified.X86_64.restrict_scoped _ _
    parentCode := im.parentCode
    parentExecute := im.parentExecute
    reversalCode := im.reversalCode
    reversalExecute := im.reversalExecute
    rootsCode := im.rootsCode
    rootsExecute := im.rootsExecute
    multiplyCode := im.multiplyCode
    multiplyExecute := im.multiplyExecute
    generator := im.generator
    radix := im.radix
    modulus := im.modulus
    inverse := im.inverse
    rootExponent := im.rootExponent
    tableOne := im.tableOne
    powerOne := im.powerOne
  }

end Crypto.Kzg.ProofImpl.X86_64
