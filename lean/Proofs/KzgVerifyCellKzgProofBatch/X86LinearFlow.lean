import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearNative
import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationJourney
import Proofs.KzgVerifyCellKzgProofBatch.X86PowerFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
open Crypto.Baseline (BorrowScope Address Authority KeepsBorrowed)
open X86
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native (platform)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : Cpu} {v : Input} {l : Layout}
    {e f d : Log} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}


open Entrance

open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open Entrance.Challenge (Invocation Delivery)
variable {img : Crypto.Kzg.CellChallenge.X86_64.Image} {rom : Rom} {a : Values}
  {es : Array CellChallenge.Entry} {h : Invocation ctx.place l v u p ys ps es s}
  {j : Delivery img h ctx.parent} {xs log weight front body zero totals setup callLog domain shifts reset rowsLog
    args resultLog weights layout final : Log}

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.G1Lincomb.X86_64 (Walk CodeHeld Schedule)
def LinearHeld (ctx : Context) : Prop :=
  ∀ k, CodeHeld ctx.place.adx (CellRoutine.target (Combination.call k) ctx.place.base) ctx.parent

inductive Combining (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | call {i x e y} (k : Linear) (auth : Authority)
      (run : Schedule ctx.place.adx (CellRoutine.target (Combination.call k) ctx.place.base) auth env i x e y) :
      Combining ctx env i x e y

theorem combination {k : Linear} {z : Linear.Header}
    (accept : Contains child (Combining ctx)) (held : LinearHeld ctx) (g : Rights ctx s)
    (site : Combination.Site ctx.place rom k l v a z u s)
    (path : Combination.Path ctx.place s e (Combination.launch ctx.place k s))
    (run : Combination.Child.Run site.child f t) :
    Flow ctx child s (e ++ f) t := by
  have first := Flow.wrapper (child := child) g path
  have inner := run.path
  change Walk ctx.place.adx (Combination.launch ctx.place k s).rip site.access.auth
    (Combination.launch ctx.place k s) f t at inner
  rw [site.setup.launched.2.1] at inner
  have small := site.access.subscope g.perm
  refine first.append ⟨inner.keeps_platform,⟨g.perm⟩,inner.borrowed_accesses small,?_⟩
  intro env tick m same
  obtain ⟨n,way,agree⟩ := inner.scheduled env small (held k) tick m same
  exact ⟨n,.call (accept env (.call k site.access.auth way)),agree⟩

theorem firstTerm (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (held : LinearHeld ctx) (g : Rights ctx s)
    (r : Delivery.Journey j rom a xs log weight front body t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body) t := by
  have first := challenge hash g r.segment
  have second := first.append (powers mul first.next r.run)
  rw [List.append_assoc (xs ++ log ++ weight)]
  exact second.append (combination g1 held second.next r.result.site r.result.path r.result.body)

#print axioms combination
#print axioms firstTerm
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
