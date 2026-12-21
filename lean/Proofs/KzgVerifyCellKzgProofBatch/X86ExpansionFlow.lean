import Proofs.KzgRootsOfUnity.Qualified.X86Platform
import Proofs.KzgBitReversal.X86Platform
import Proofs.KzgVerifyCellKzgProofBatch.X86ExpansionWeighted
import Proofs.KzgVerifyCellKzgProofBatch.X86WeightedFlow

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

open Crypto.BlsXmd.X86_64 (stable_of_platform)
open private Invocation.codeAt from Proofs.KzgBitReversal.X86Equal

inductive Expanding (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | roots {i x e y} (auth : Authority)
      (run : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedSchedule
        (Expansion.target ctx.place .roots) auth env i x e y) : Expanding ctx env i x e y
  | reverse {i x e y} (run : Crypto.KzgBitReversal.X86_64.ScheduledExecution
      Crypto.KzgBitReversal.x86Instructions (Expansion.target ctx.place .reverse)
      ctx.place.auth env i x e y) : Expanding ctx env i x e y

theorem expansion (accept : Contains child (Expanding ctx)) (g : Rights ctx s)
    (r : Expansion.Run ctx.place s e t) : Flow ctx child s e t := by
  cases r with
  | @done _ log1 _ log2 mid out first second roots reverse =>
    have one := Flow.wrapper (child := child) g roots.path
    have two : Flow ctx child (Expansion.launch ctx.place .roots s) log1 mid := by
      have path := roots.body.path
      have full : ScopedAuthority ctx.parent first.call.authority := first.auth.symm ▸ g.perm
      have small : ScopedAuthority ctx.parent first.call.borrowed.authority :=
        ⟨fun p h => full.read p h.1, fun p h => full.write p h.1, fun p h => full.exec p h.1⟩
      refine ⟨path.keeps_platform,⟨g.perm⟩,path.borrowed_accesses small,?_⟩
      intro env tick m same
      obtain ⟨n,way,agree⟩ := path.scheduled env small
        (fun r j hj => full.exec _ (first.call.codeExec r j hj).2)
        (fun j hj => full.exec _ (first.call.multiplyExec j hj).2) tick m same
      exact ⟨n,.call (accept env (.roots _ way)),agree⟩
    have three := (one.append two).append (.wrapper two.next reverse.path)
    have path := reverse.body.path
    unfold Expansion.ReversePath at path
    rw [second.machine,second.auth] at path
    have allowed := path.borrowed_accesses g.perm
    refine three.append ⟨stable_of_platform path.keeps_platform,⟨g.perm⟩,allowed,?_⟩
    intro env tick m same
    have text := second.call.codeAccess
    rw [second.auth] at text
    obtain ⟨n,way,agree⟩ := path.scheduled env allowed
      (fun j hj => g.perm.exec _ (text _ (Invocation.codeAt second.call j
        (by simpa only [Crypto.KzgBitReversal.X86_64.image_length] using hj))).2) tick m same
    exact ⟨n,.call (accept env (.reverse way)),agree⟩

theorem expanded
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (held : LinearHeld ctx) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx)) (clr : Contains child (Clearing ctx))
    (exp : Contains child (Expanding ctx)) (g : Rights ctx s)
    (r : Delivery.Expanded j rom a xs log weight front body zero totals setup callLog domain t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog ++ domain) t := by
  have first := weighted hash mul g1 held add vec clr g r.weighted
  exact first.append (expansion exp first.next r.run)

#print axioms expansion
#print axioms expanded
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
