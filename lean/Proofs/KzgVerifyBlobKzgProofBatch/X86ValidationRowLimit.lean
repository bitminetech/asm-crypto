import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationCosts

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)



open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Dispatch (target)
open Calculate (call launch)

variable {img : Challenge.X86_64.Image} {l : Layout} {proofs : Region} {p : Placement}
  {base k : Address} {b : Blob} {c proof : Bytes48} {adx : Bool} {auth : Authority} {s u : Cpu} {es : RowTrace} {which : Check}


noncomputable def hashCost   :=
  Challenge.X86_64.stepBound

noncomputable def rowLimit (adx : Bool) :=
  7 + pointCost adx + 2 + 6 + parseCost + 2 + 13 + hashCost +
    13 + evalCost adx + 7 + pointCost adx

private theorem sumBounds {a b c d e f g h i j k l A B C D E F G H I J K L : Nat}
    (a1 : a ≤ A) (b1 : b ≤ B) (c1 : c ≤ C) (d1 : d ≤ D) (e1 : e ≤ E) (f1 : f ≤ F)
    (g1 : g ≤ G) (h1 : h ≤ H) (i1 : i ≤ I) (j1 : j ≤ J) (k1 : k ≤ K) (l1 : l ≤ L) :
    a + b + c + d + e + f + g + h + i + j + k + l ≤ A + B + C + D + E + F + G + H + I + J + K + L := by omega

theorem bodyBound (h : Body img l proofs p base k b c proof adx auth s es u which) :
    rowSteps es ≤ rowLimit adx := by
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
    exact prep.run.bound

#print axioms bodyBound
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
