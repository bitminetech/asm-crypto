import Proofs.KzgVerifyCellKzgProofBatch.ARMValidationContinue
import Proofs.KzgVerifyCellKzgProofBatch.ARMValidationEvents

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open Crypto.Baseline (BorrowScope)
open Challenge (Invocation Delivery)
open Challenge.Delivery (SuccessPlan PublishedExit Success)
open Crypto.Kzg.BatchImages.ArrayLengths (parsed_size)


variable {img : Crypto.Kzg.CellChallenge.ARM64.Image} {rom : Rom} {outer other : BorrowScope} {tr : Trace}


structure Plan (img : Crypto.Kzg.CellChallenge.ARM64.Image) (rom : Rom) (outer : BorrowScope)
    (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  resources : Resources c l v u
  restore : ∀ {tr route s}, Run c l v u tr route s → failure route → Restore u s
  next : ∀ {tr p ys ps s}, Run c l v u tr (.proofs p ys (some ps)) s →
    Continue img rom outer c l v u p ys ps s

inductive Journey (img : Crypto.Kzg.CellChallenge.ARM64.Image) (rom : Rom) (outer : BorrowScope)
    (c : Context) (l : Layout) (v : Input) (u : State) : Observations → State → Prop where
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
    exact .inl ⟨ref,live.trans d.resources.screen.loaded.live,top,ret,saved⟩
  | reject _ run bad _ =>
    exact .inl ((run.rejected bad).publish (d.restore run bad)).1
  | success _ _ done => exact .inr done.publish

theorem Plan.paired (d : Plan img rom outer c l v u) (e : Plan img rom other c l v w)
    (sp : u.sp = w.sp)
    (ret : (frameMem u 96).read64 (u.sp - 96#64 + 8#64) =
      (frameMem w 96).read64 (w.sp - 96#64 + 8#64)) :
    ∃ xs s t, Journey img rom outer c l v u xs s ∧ Journey img rom other c l v w xs t := by
  have same : stack u = stack w := by simp only [stack,sp]
  obtain ⟨tr,route,s,t,n,h,g⟩ := d.resources.paired e.resources sp ret
  by_cases fail : failure route
  · have r := h.rejected fail
    have q := g.rejected fail
    have left := d.restore h fail
    have right := e.restore g fail
    refine ⟨_,returned s,returned t,.reject n h fail (r.path left),?_⟩
    rw [r.trace q same left right ret]
    exact .reject n g fail (q.path right)
  cases route with
  | returned => exact ⟨_,s,t,.early n h,.early n g⟩
  | commitmentError | cellError => exact absurd trivial fail
  | proofs p ys ps =>
    cases ps with
    | none => exact absurd trivial fail
    | some ps =>
      obtain ⟨xs,m,k,b,f⟩ := (d.next h).paired (e.next g) h same ret
      exact ⟨_,m,k,.success n h b,.success n g f⟩

#print axioms Journey.publish
#print axioms Plan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
