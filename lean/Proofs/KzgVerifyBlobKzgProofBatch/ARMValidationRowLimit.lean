import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationCosts

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)



open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Dispatch (target)
open Calculate (call launch)
open Crypto.Kzg.Challenge.ARM64 (address)
variable {img : Challenge.ARM64.Image} {l : Layout} {proofs : Region} {p : Placement}
  {base k : Address} {b : Blob} {c proof : Bytes48}  {s u : State} {es : RowTrace} {which : Check}


noncomputable def hashCost (img : Challenge.ARM64.Image) (p : Placement) (base k : Address) (r : Region) :=
  let origin := target p (call false) base
  let temp := (BatchImages.Workspace.slot r 131072 393216).base
  Challenge.ARM64.stepBound + Challenge.ARM64.Accelerated.budget
    (address img origin .hash) (k - 96#64) (temp + 8#64) (origin + 180#64)

noncomputable def rowLimit (img : Challenge.ARM64.Image) (p : Placement) (base k : Address) (r : Region) :=
  7 + pointCost + 2 + 6 + parseCost + 2 + 13 + hashCost img p base k r +
    13 + evalCost + 7 + pointCost

private theorem sumBounds {a b c d e f g h i j k l A B C D E F G H I J K L : Nat}
    (a1 : a ≤ A) (b1 : b ≤ B) (c1 : c ≤ C) (d1 : d ≤ D) (e1 : e ≤ E) (f1 : f ≤ F)
    (g1 : g ≤ G) (h1 : h ≤ H) (i1 : i ≤ I) (j1 : j ≤ J) (k1 : k ≤ K) (l1 : l ≤ L) :
    a + b + c + d + e + f + g + h + i + j + k + l ≤ A + B + C + D + E + F + G + H + I + J + K + L := by omega

theorem bodyBound (h : Body img l proofs p base k b c proof s es u which) :
    rowSteps es ≤ rowLimit img p base k l.row.scratch := by
  cases h with
  | commitment run _ _ =>
    obtain ⟨a1,b1⟩ := pointBound run
    refine sumBounds a1 b1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals exact Nat.zero_le _
  | parse start _ run _ _ =>
    obtain ⟨a1,b1⟩ := pointBound start.point
    obtain ⟨d1,e1⟩ := parserBound run
    refine sumBounds a1 b1 (gateBound .commitment base _) d1 e1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals exact Nat.zero_le _
  | proofPoint prep cost _ run _ =>
    obtain ⟨a1,b1⟩ := pointBound prep.before.commitment.point
    obtain ⟨d1,e1⟩ := parserBound prep.before.parse
    obtain ⟨k1,l1⟩ := pointBound run
    refine sumBounds a1 b1 (gateBound .commitment base _) d1 e1 (gateBound .parse base _)
      (prepBound false p base _) ?_ (prepBound true p base _) cost k1 l1
    have hash := prep.run.bound
    have h := prep.challenge.invoke.args
    change _ ≤ Challenge.ARM64.fullBound img (target p (call false) base) (launch false p base _) at hash
    rw [Challenge.ARM64.fullBound,Challenge.ARM64.scratchData,h.stack,h.temp] at hash
    exact hash

#print axioms bodyBound
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
