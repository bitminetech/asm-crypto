import Proofs.KzgG1Lincomb.RISCVEqual
import Proofs.KzgProofImpl.LinearData
import Proofs.KzgProofImpl.RISCVOpening
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (List Access)}
variable {j : Session c} {j' : Session d}

noncomputable def linearCtx (c : Context) (u : CPU) : G1Lincomb.RISCV64.Context :=
  ⟨Crypto.BlsFp6Mul.RISCV64.view (linearScope c.req c.frame) u,4096,168232⟩

structure LinearImage (rom : Region → Prop) (c : Context) (u : CPU) : Prop where
  code : Loaded (G1Lincomb.RISCV64.imagesAt u.pc) (linearCtx c u).entry.mem
  exec : CodeGrants G1Lincomb.Image.riscvInstructions u.pc (linearCtx c u).entry
  installed : G1Lincomb.RISCV64.Installed rom (linearCtx c u)

def Placed (rom : Region → Prop) (j : Session c) :=
  ∀ u : CPU, u.pc = Edge.receiver c.base .linear → u.reg 2#5 = c.frame.low →
    G1Lincomb.RISCV64.request u 4096 168232 = c.req.combination →
    (∀ p, j.rom p → u.mem.cells p = c.entry.mem.cells p) → LinearImage rom c u

structure Admitted (rom : Region → Prop) (c : Context) (st : TrustedSetup) (u : CPU) : Prop where
  call : G1Lincomb.RISCV64.Admission rom (linearCtx c u)
  data : LinearData c.req st (view c.entry) (restrictMem (linearScope c.req c.frame) (view u))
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
  have entry := data.limit (linearScope c.req c.frame)
  have read (p) (hp : G1Lincomb.available c.req.combination (G1Lincomb.RISCV64.layoutAt u) p) : available c.req c.frame p :=
    hp.elim (fun x => .inl (l.linear_live x)) (fun x => .inr (l.child _ (z.area.inside _ x)))
  have write (p) (hp : c.req.combination.writable p ∨ (G1Lincomb.RISCV64.layoutAt u).area.Contains p) :
      c.frame.area.Contains p ∨ c.req.writable p :=
    hp.elim (fun x => .inr (l.linear_writable x)) (fun x => .inl (l.child _ (z.area.inside _ x)))
  refine ⟨⟨⟨?_,im.code,im.exec,?_,?_⟩,?_,trivial,?_,im.installed⟩,entry,markedReady.value⟩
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
    change u.reg 1#5 &&& ~~~(1#64) = u.reg 1#5
    rw [a.push.ret];exact image.ret _

#print axioms Transit.admit_linear

end Crypto.Kzg.ProofImpl.RISCV64
