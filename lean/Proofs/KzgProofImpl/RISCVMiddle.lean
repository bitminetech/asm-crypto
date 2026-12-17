import Proofs.KzgProofImpl.RISCVDomainBack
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

open Crypto.Kzg.QuotientInDomain (domain)
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {es fs : List (List Access)} {m n : Arm64.Memory} {st st' : TrustedSetup}

/-- Data carried from evaluation to the domain call. -/
structure ValueAt (c : Context) (m : Arm64.Memory) (t : CPU) : Prop where
  running : Running c t
  pc : t.pc = c.base + 64#64
  fixed : Crypto.Kzg.ProofImpl.Fixed c.req m (view t)
  result : residue (view t) c.req.y = FrInverse.encodeValue (c.req.eval.answer m)

theorem Evaluated.value_at (a : Evaluated c s t) (before : Crypto.Kzg.ProofImpl.Fixed c.req m (view s)) :
    ValueAt c m t := by
  have eq := before.eval a.running.active.ready.layout.valid
  have h := a.result
  rw [Evaluate.Request.answer,eq.1,eq.2] at h
  exact ⟨a.running,a.pc,before.trans a.fixed,h⟩

theorem ValueAt.start (a : ValueAt c m s) (valid : c.req.eval.Canonical m)
    (b : DomainDone c s t) (r : Rewound false c t u es) : Seed c m u := by
  have ok := a.running.active.ready.layout.valid
  have rm := Still.of_stack a.running.active.ready.layout r.stable
  have late := b.stable.trans rm.stable
  have value := (late.value.residue_eq ok.value rfl).trans a.result
  have fixed := a.fixed.trans late.shared
  have roots : QuotientInDomain.Generated c.req.roots (view u) := by
    intro i j
    have cell := rm.hold ok.roots_inside _ (Crypto.KzgBitReversal.address_in_arena (base := c.req.roots.base)
      (bits := 12) (stride := 32) ok.roots i j)
    simpa only [Arm64.Memory.read8,cell] using b.roots i j
  exact ⟨r.after,fixed,value,Pending.start ok valid fixed value roots⟩

structure CombinedArgs (c : Context) (st : TrustedSetup) (m : Arm64.Memory) (t : CPU) : Prop where
  running : Running c t
  pc : t.pc = c.base + 274#64
  inputs : ReadyLinear c.req st m (view t)

variable {side : Bool} {L : Loop}

theorem middle_pair (handles : Handles L c d) (same : Public c d)
    (point : c.req.eval.atZ m = d.req.eval.atZ n)
    (a : Seed c m s) (b : Seed d n t) (x : c.req.Setup st m) (y : d.req.Setup st' n)
    {hist : List (List Access)} (ok : L.safe false c hist s) (ok' : L.safe true d hist t) :
    ∃ u v es, CombinedArgs c st m u ∧ CombinedArgs d st' n v ∧
      L.safe false c (hist ++ es) u ∧ L.safe true d (hist ++ es) v ∧ es.length ≤ loopCost L c := by
  have right := b.pending
  rw [← point] at right
  obtain ⟨u,v,e,p,q,k⟩ := loops_pair handles same ok ok' a.index b.index a.pending right
  rw [point] at q
  exact ⟨u,v,e,⟨p.after.running,p.after.pc,a.finish x p⟩,⟨q.after.running,q.after.pc,b.finish y q⟩,
    p.safe,q.safe,k⟩

#print axioms middle_pair

end Crypto.Kzg.ProofImpl.RISCV64
