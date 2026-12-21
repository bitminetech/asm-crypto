import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationPublish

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

omit [FeatureProfile] in
theorem Run.transcript (r : Run c l v u tr (.proofs p ys (some ps)) s) :
    ∃ es a, Transcript.Content v p ys.toArray ps.toArray es ∧
      Values.Valid v p.rows.toArray ys.toArray ps.toArray a := by
  have done := r.success
  have size : p.size = v.commitments.size := by
    simpa [Table.Prefix.size] using parsed_size _ _ done.parsed.commitmentsOK
  obtain ⟨es,data⟩ := Transcript.build done.parsed size done.state.table.bounded
  obtain ⟨a,ok⟩ := done.parsed.values
  exact ⟨es,a,data,ok⟩

structure Continue (img : Crypto.Kzg.CellChallenge.X86_64.Image) (rom : Rom) (outer : BorrowScope)
    (c : Context) (l : Layout) (v : Input) (u : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : Cpu) : Prop where
  path : Challenge.Launch c l v u p ys ps s
  site : Challenge.Site c (Challenge.launch c s)
  mapped : Challenge.Mapped l v
  grants : ∀ {es a} (h : Invocation c l v u p ys ps es s),
    Values.Valid v p.rows.toArray ys.toArray ps.toArray a →
    ∃ j : Delivery img h outer, SuccessPlan j rom a

inductive Computed (img : Crypto.Kzg.CellChallenge.X86_64.Image) (rom : Rom) (outer : BorrowScope)
    (c : Context) (l : Layout) (v : Input) (u : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : Cpu) :
    Events → Cpu → Prop where
  | mk {es a xs t} {h : Invocation c l v u p ys ps es s} {j : Delivery img h outer}
      (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
      (plan : SuccessPlan j rom a) (run : Success j rom a xs t) :
      Computed img rom outer c l v u p ys ps s xs t

theorem Computed.publish {xs} (h : Computed img rom outer c l v u p ys ps s xs t) :
    PublishedExit l v u t := by
  cases h with
  | mk ok d r => exact r.publish d ok

theorem Continue.paired (d : Continue img rom outer c l v u p ys ps s)
    (e : Continue img rom other c l v w p ys ps t)
    (r : Run c l v u tr (.proofs p ys (some ps)) s)
    (same : stack u = stack w) :
    ∃ xs m n, Computed img rom outer c l v u p ys ps s xs m ∧
      Computed img rom other c l v w p ys ps t xs n := by
  obtain ⟨es,a,data,ok⟩ := r.transcript
  obtain ⟨j,first⟩ := d.grants ⟨d.path,d.site,d.mapped,data⟩ ok
  obtain ⟨k,second⟩ := e.grants ⟨e.path,e.site,e.mapped,data⟩ ok
  obtain ⟨xs,m,n,b,f⟩ := first.paired second ok same
  exact ⟨xs,m,n,.mk ok first b,.mk ok second f⟩

#print axioms Run.transcript
#print axioms Computed.publish
#print axioms Continue.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
