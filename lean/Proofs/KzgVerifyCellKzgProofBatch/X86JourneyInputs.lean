import Proofs.KzgVerifyCellKzgProofBatch.X86CheckOutside

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open Crypto.Baseline (BorrowScope)
open Challenge (Invocation Delivery)
open Challenge.Delivery (SuccessPlan PublishedExit Success)
open Crypto.Kzg.BatchImages.ArrayLengths (parsed_size)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

variable {img : Crypto.Kzg.CellChallenge.X86_64.Image} {rom : Rom} {outer other : BorrowScope} {tr : Trace}


open Crypto.BlsMillerLoop (Unchanged)

omit [FeatureProfile] in
theorem Run.preserveInputs {route} (r : Run c l v u tr route s)
    (a : Resources c l v u) (i : Layout.Source) :
    Unchanged (byteView u.mem) (byteView s.mem) (l.source i) := by
  have space := a.screen.entry.space
  exact fun q hit => r.outside a q (fun z => space.inputs i q ⟨z,hit⟩)
    (fun z => (space.valid.stable i).1 q ⟨hit,z⟩)

theorem Computed.preserveInputs {xs} (r : Computed img rom outer c l v u p ys ps s xs t)
    (i : Layout.Source) :
    Unchanged (byteView s.mem) (byteView t.mem) (l.source i) := by
  cases r with
  | mk ok d run =>
    cases run with
    | @mk _ m verdict _ =>
      have endMem := (verdict.publish d.packet ok (d.restore verdict).save d.entry).2
      rw [endMem]
      cases verdict with
      | mk before after =>
        have b := before.inputs d.packet.start
        have space := b.room.space
        intro q hit
        have free := fun z => space.inputs i q ⟨z,hit⟩
        have away := fun z => (space.valid.stable i).1 q ⟨hit,z⟩
        have miss := fun z => (space.valid.stable i).2 q ⟨hit,z⟩
        refine Eq.trans ?_ (before.outside (d.inputs i) q hit free away)
        cases after with
        | mk packet args covered _ _ res _ _ =>
          have data := packet.packet b.room b.points b.stored
          exact (args.outside data res q (covered i q hit) free away miss).trans
            (packet.outside b.room q free away)

theorem Journey.preserveInputs {xs} (r : Journey img rom outer c l v u xs s)
    (d : Plan img rom outer c l v u) (i : Layout.Source) :
    Unchanged (byteView u.mem) (byteView s.mem) (l.source i) := by
  cases r with
  | early _ run => exact run.preserveInputs d.resources i
  | reject _ run bad _ =>
    have mem := ((run.rejected bad).publish (d.restore run bad) d.resources.screen.entry).2
    rw [mem]
    exact run.preserveInputs d.resources i
  | success _ run done =>
    exact (run.preserveInputs d.resources i).trans (done.preserveInputs i)

#print axioms Run.preserveInputs
#print axioms Computed.preserveInputs
#print axioms Journey.preserveInputs
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
