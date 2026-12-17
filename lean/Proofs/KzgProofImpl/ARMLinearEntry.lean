import Proofs.KzgG1Lincomb.ARMEqual
import Proofs.KzgProofImpl.LinearData
import Proofs.KzgProofImpl.ARMOpening
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (InstructionObservation)}

noncomputable def linearCtx (c : Context) (u : State) : G1Lincomb.ARM64.Context :=
  ⟨Crypto.BlsFp12Mul.ARM64.view (linearScope c.req c.frame) u,4096,168232⟩

structure LinearImage (rom : Region → Prop) (c : Context) (u : State) : Prop where
  code : (G1Lincomb.ARM64.wrapper u.pc).CodeLoaded (linearCtx c u).entry.mem
  installed : G1Lincomb.ARM64.Installed rom (linearCtx c u)

def Placed (rom : Region → Prop) (c : Context) :=
  ∀ u : State, u.pc = Edge.receiver c.base .linear → u.sp = c.frame.low →
    G1Lincomb.ARM64.request u 4096 168232 = c.req.combination →
    Unchanged c.req c.frame (view c.entry) (view u) → (∀ p, u.mem.perm p = c.entry.mem.perm p) → LinearImage rom c u

structure Admitted (rom : Region → Prop) (c : Context) (st : TrustedSetup) (u : State) : Prop where
  call : G1Lincomb.ARM64.Admission rom (linearCtx c u)
  data : LinearData c.req st (view c.entry) (restrictMem (linearScope c.req c.frame) (view u))
  value : residue (view u) c.req.y = FrInverse.encodeValue (c.req.eval.answer (view c.entry))

theorem Transit.admit_linear (a : Transit c .linear s u es)
    (h : CombinedArgs c st (view c.entry) s) (im : LinearImage rom c u) :
    Admitted rom c st u := by
  have l := a.push.active.ready.layout
  have b := a.push.active.ready
  have z := a.linear_child
  have eq : (linearCtx c u).req = c.req.combination := a.linear_request
  have markedReady := h.inputs.at_call l a.memory
  have data : LinearData c.req st (view c.entry) (view u) :=
    ⟨markedReady.setup,marked l h.inputs a.memory,markedReady.exact⟩
  have entry := data.limit (linearScope c.req c.frame)
  have read (p) (hp : G1Lincomb.available c.req.combination (G1Lincomb.ARM64.layoutAt u) p) : available c.req c.frame p :=
    hp.elim (fun x => .inl (l.linear_live x)) (fun x => .inr (l.child _ (z.area.inside _ x)))
  have write (p) (hp : c.req.combination.writable p ∨ (G1Lincomb.ARM64.layoutAt u).area.Contains p) :
      c.frame.area.Contains p ∨ c.req.writable p :=
    hp.elim (fun x => .inr (l.linear_writable x)) (fun x => .inl (l.child _ (z.area.inside _ x)))
  refine ⟨⟨⟨?_,im.code,?_,?_⟩,?_,a.push.live,?_,im.installed⟩,entry,markedReady.value⟩
  · rw [eq];exact a.linear_layout.toLayout
  · intro p hp
    rw [eq] at hp
    exact restrict_byte_read (linear_held _ _ _) (b.read p (read p hp))
  · intro p hp
    rw [eq] at hp
    have ok := b.write p (write p hp)
    exact restrict_byte_write (sc := linearScope c.req c.frame)
      (hp.elim (fun x => .inr x) (fun x => .inl (z.area.inside _ x))) ok
  · rw [eq];exact entry.inputs
  · constructor
    change u.spAligned = true
    have al : u.sp.toNat % 16 = 0 := by rw [a.push.stack];exact l.stack
    simp [Arm64.State.spAligned,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask al]

#print axioms Transit.admit_linear

end Crypto.Kzg.ProofImpl.ARM64
