import Proofs.KzgProofImpl.Fit
import Proofs.KzgProofImpl.ARMLanded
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

variable {es : List (InstructionObservation)}

theorem Transit.eval_child (a : Transit c .evaluate s u es) :
    Child c.frame (Evaluate.ARM64.layoutAt u) := by
  refine a.start.active.ready.layout.childStack 0 ?_ ?_ ?_ ?_
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] using a.push.stack
  · change 624 + 0 ≤ 1520
    decide
  · change 64 + 96 ≤ 160
    decide
  · change (0 + 160) % 16 = 0
    decide

theorem Transit.eval_layout (a : Transit c .evaluate s u es) :
    Evaluate.Layout c.req.eval (Evaluate.ARM64.layoutAt u) := by
  have l := a.start.active.ready.layout
  have b := a.eval_child
  exact l.eval_layout b (by change (160-96) % 8 = 0;decide)

theorem Transit.hit_child (a : Transit c .hit s u es) :
    Child c.frame (QuotientInDomain.ARM64.layoutAt u) := by
  refine a.start.active.ready.layout.childStack 0 ?_ ?_ ?_ ?_
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] using a.push.stack
  · change 624 + 0 ≤ 1520
    decide
  · change 64 + 96 ≤ 160
    decide
  · change (0 + 160) % 16 = 0
    decide

theorem Transit.hit_layout (a : Transit c .hit s u es) (hi : i < 4096) :
    QuotientInDomain.Layout (c.req.hit i) (QuotientInDomain.ARM64.layoutAt u) := by
  have l := a.start.active.ready.layout
  have b := a.hit_child
  exact l.hit_layout hi b (by change (160-96) % 8 = 0;decide)

theorem Transit.linear_child (a : Transit c .linear s u es) :
    ChildFit c.frame (G1Lincomb.ARM64.layoutAt u) := by
  refine a.start.active.ready.layout.fitStack 0 ?_ ?_ ?_ ?_
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] using a.push.stack
  · change 1520 + 0 ≤ 1520
    decide
  · change 96 ≤ 96
    decide
  · change (0 + 96) % 16 = 0
    decide

theorem Transit.linear_layout (a : Transit c .linear s u es) :
    G1Lincomb.Enough c.req.combination (G1Lincomb.ARM64.layoutAt u) := by
  have l := a.start.active.ready.layout
  have b := a.linear_child
  exact ⟨l.linear_layout b.stack b.good b.area,by change 37160+32*4096 ≤ 168232;decide⟩

end Crypto.Kzg.ProofImpl.ARM64
