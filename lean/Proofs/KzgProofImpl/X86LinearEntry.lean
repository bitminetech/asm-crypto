import Proofs.KzgG1Lincomb.X86Equal
import Proofs.KzgProofImpl.LinearData
import Proofs.KzgProofImpl.X86Opening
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

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (Event)}
variable {j : Session c} {j' : Session d}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.Domain.Qualified.X86_64 (incoming)
def linearCtx (c : Context) (u : Cpu) : G1Lincomb.X86_64.Context :=
  ⟨u,4096,168232,c.adx,linearAuth c u⟩

theorem Transit.linear_region (a : Transit c .linear s u es) :
    (G1Lincomb.X86_64.layoutAt u).area = c.frame.part 0 1480 := by
  change stackRegion (u.regs.get .rsp) 1480 = _
  rw [stackRegion,a.push.stack,BitVec.sub_sub]
  unfold Stack.part Stack.area stackRegion Crypto.HMACSHA256.regionSlice
  simp only [Context.frame,layoutAt,Stack.bytes,Stack.low,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem Transit.linear_link (a : Transit c .linear s u es) (im : ImageFacts j) :
    G1Lincomb.X86_64.Link (linearCtx c u) := by
  have h := a.push.active.ready
  have l := h.layout
  have foot := l.good.link (by change 8 ≤ 1488;decide)
  have pin (i : Nat) (hi : i < 8) : (incoming u).Contains (u.regs.get .rsp + BitVec.ofNat 64 i) := by
    rw [incoming,a.push.stack]
    exact caller_region_contains_offset _ foot.valid i hi
  have inside (p) (hp : (incoming u).Contains p) := l.child p (foot.inside p (by rw [incoming,a.push.stack] at hp;exact hp))
  have sep : (G1Lincomb.X86_64.layoutAt u).area.Disjoint (incoming u) := by
    rw [a.linear_region,incoming,a.push.stack,← link_eq c.entry]
    exact l.good.separate 0 1480 1480 8 (by decide) (by change 1480+8 ≤ 1544;decide)
  refine ⟨?_,fun i hi => h.read _ (.inr (inside _ (pin i hi))),?_⟩
  · change canonical (u.mem.readSize .q (u.regs.get .rsp)) = true
    rw [a.push.ret];exact im.ret _
  · intro i hi no
    exact no.2.elim (fun hit => sep _ ⟨hit,pin i hi⟩)
      (fun hit => l.apart _ (.inr (l.linear_writable hit)) (inside _ (pin i hi)))


structure LinearImage (rom : Region → Prop) (c : Context) (u : Cpu) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded (G1Lincomb.X86_64.instructions c.adx) u.rip u
  rights : CodeAuthority (G1Lincomb.X86_64.instructions c.adx) u.rip (linearAuth c u)
  installed : G1Lincomb.X86_64.Installed rom (linearCtx c u)

def Placed (rom : Region → Prop) (j : Session c) :=
  ∀ u : Cpu, u.rip = Edge.receiver c.adx c.base .linear → u.regs.get .rsp = c.frame.low - 8#64 →
    G1Lincomb.X86_64.request u 4096 168232 = c.req.combination →
    Unchanged c.req c.frame (view c.entry) (view u) → LinearImage rom c u

structure Admitted (rom : Region → Prop) (c : Context) (st : TrustedSetup) (u : Cpu) : Prop where
  call : G1Lincomb.X86_64.Admission rom (linearCtx c u)
  data : LinearData c.req st (view c.entry) (view u)
  value : residue (view u) c.req.y = FrInverse.encodeValue (c.req.eval.answer (view c.entry))

theorem Transit.admit_linear (a : Transit c .linear s u es)
    (h : CombinedArgs c st (view c.entry) s) (im : LinearImage rom c u) (image : ImageFacts j) :
    Admitted rom c st u := by
  have l := a.push.active.ready.layout
  have b := a.push.active.ready
  have z := a.linear_child
  have eq : (linearCtx c u).req = c.req.combination := a.linear_request
  have markedReady := h.inputs.at_call l a.memory
  have data : LinearData c.req st (view c.entry) (view u) :=
    ⟨markedReady.setup,marked l h.inputs a.memory,markedReady.exact⟩
  have entry := data
  have read (p) (hp : G1Lincomb.available c.req.combination (G1Lincomb.X86_64.layoutAt u) p) : available c.req c.frame p :=
    hp.elim (fun x => .inl (l.linear_live x)) (fun x => .inr (l.child _ (z.area.inside _ x)))
  have write (p) (hp : c.req.combination.writable p ∨ (G1Lincomb.X86_64.layoutAt u).area.Contains p) :
      c.frame.area.Contains p ∨ c.req.writable p :=
    hp.elim (fun x => .inr (l.linear_writable x)) (fun x => .inl (l.child _ (z.area.inside _ x)))
  refine ⟨⟨⟨?_,im.code,im.rights,?_,?_⟩,?_,a.push.live,?_,im.installed⟩,entry,markedReady.value⟩
  · rw [eq];exact a.linear_layout.toLayout
  · intro p hp
    rw [eq] at hp
    exact b.read p (read p hp)
  · intro p hp
    rw [eq] at hp
    have ok := b.write p (write p hp)
    exact ⟨ok.1,ok.2,Or.symm hp⟩
  · rw [eq];exact entry.inputs
  · exact a.linear_link image

#print axioms Transit.admit_linear

end Crypto.Kzg.ProofImpl.X86_64
