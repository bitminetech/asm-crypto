import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationContinue
import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationEvents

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


structure Plan (img : Crypto.Kzg.CellChallenge.X86_64.Image) (rom : Rom) (outer : BorrowScope)
    (c : Context) (l : Layout) (v : Input) (u : Cpu) : Prop where
  resources : Resources c l v u
  restore : ∀ {tr route s}, Run c l v u tr route s → failure route → Restore u s c
  next : ∀ {tr p ys ps s}, Run c l v u tr (.proofs p ys (some ps)) s →
    Continue img rom outer c l v u p ys ps s

inductive Journey (img : Crypto.Kzg.CellChallenge.X86_64.Image) (rom : Rom) (outer : BorrowScope)
    (c : Context) (l : Layout) (v : Input) (u : Cpu) : Observations → Cpu → Prop where
  | early {tr : Trace} {s} (within : tr.length ≤ budget c v)
      (run : Run c l v u tr .returned s) : Journey img rom outer c l v u tr.events s
  | reject {tr : Trace} {route s} (within : tr.length ≤ budget c v) (run : Run c l v u tr route s)
      (bad : failure route) (last : Blocks.Path c s (returning s) (returned s)) :
      Journey img rom outer c l v u (tr.events ++ (returning s)) (returned s)
  | success {tr : Trace} {p ys ps s tail t} (within : tr.length ≤ budget c v)
      (run : Run c l v u tr (.proofs p ys (some ps)) s)
      (done : Computed img rom outer c l v u p ys ps s tail t) :
      Journey img rom outer c l v u (tr.events ++ tail) t

theorem Journey.publish {xs} (h : Journey img rom outer c l v u xs s)
    (d : Plan img rom outer c l v u) :
    NoValue v u s ∨ PublishedExit l v u s := by
  cases h with
  | early _ run =>
    obtain ⟨ref,live,top,ret,_,saved⟩ := run.earlyResult
    exact .inl ⟨ref,live,top,ret,saved⟩
  | reject _ run bad _ =>
    exact .inl ((run.rejected bad).publish (d.restore run bad) d.resources.screen.entry).1
  | success _ _ done => exact .inr done.publish

theorem Plan.paired (d : Plan img rom outer c l v u) (e : Plan img rom other c l v w)
    (sp : u.regs.get .rsp = w.regs.get .rsp) :
    ∃ xs s t, Journey img rom outer c l v u xs s ∧ Journey img rom other c l v w xs t := by
  have same : stack u = stack w := by simp only [stack,sp]
  obtain ⟨tr,route,s,t,n,h,g⟩ := d.resources.paired e.resources sp
  by_cases fail : failure route
  · have r := h.rejected fail
    have q := g.rejected fail
    have left := d.restore h fail
    have right := e.restore g fail
    refine ⟨_,returned s,returned t,.reject n h fail (r.path left),?_⟩
    rw [r.trace q same]
    exact .reject n g fail (q.path right)
  cases route with
  | returned => exact ⟨_,s,t,.early n h,.early n g⟩
  | commitmentError | cellError => exact absurd trivial fail
  | proofs p ys ps =>
    cases ps with
    | none => exact absurd trivial fail
    | some ps =>
      obtain ⟨xs,m,k,b,f⟩ := (d.next h).paired (e.next g) h same
      exact ⟨_,m,k,.success n h b,.success n g f⟩

#print axioms Journey.publish
#print axioms Plan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
