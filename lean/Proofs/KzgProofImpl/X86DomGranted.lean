import Proofs.KzgProofImpl.X86History
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)
open Crypto.X86_64 (Environment ReportedAccess byteView_read64)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.Domain.Qualified.X86_64 (shifted)
open Crypto.Kzg.Evaluate.X86_64 (same_cells)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
variable {es fs gs : List Event} {m n : Mem} {a : Edge}



open Crypto.Kzg.Domain.Qualified.X86_64 (Call StaticMap Invocation table frame incoming)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
variable {j : Session c} {k' : Session d}
noncomputable def Transit.domain_actual (a : Transit c .domain s u es)
    (r : Reached j fs u m)
    (aligned : canonical (Edge.link c.base .domain) = true)
    (im : StaticMap c.auth c.profile (Edge.receiver c.adx c.base .domain) {u with mem := m}) :
    Invocation c.profile (Edge.receiver c.adx c.base .domain) {u with mem := m} := by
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
    returnAddress := by change canonical (m.readSize .q (u.regs.get .rsp)) = true;rw [r.held.link l a.push.stack,a.push.ret];exact aligned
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


noncomputable def Transit.domainCall (a : Transit c .domain s u fs)
    (r : Reached j es u m) (im : ImageFacts j) : Call c.profile (domBase c) :=
  ⟨{u with mem := m},a.domain_actual r (im.ret .domain)
    (im.domain {u with mem := m} a.push.pc a.push.stack a.domain_request r.actual).1⟩

theorem Transit.domainMap (a : Transit c .domain s u fs)
    (r : Reached j es u m) (im : ImageFacts j) : RegionMap j (domScope c (a.domainCall r im).cpu) := by
  apply RegionMap.of_shared (im.domain {u with mem := m} a.push.pc a.push.stack a.domain_request r.actual).2
  intro p hp
  exact ((a.domainCall r im).ready.writable p hp).2.1

end Crypto.Kzg.ProofImpl.X86_64
