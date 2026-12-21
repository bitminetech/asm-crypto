import Proofs.KzgG1Fft.X86Schedule
import Proofs.KzgVerifyCellKzgProofBatch.X86PacketBridge
import Proofs.KzgVerifyCellKzgProofBatch.X86TermsFlow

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
open Packing (target entered enterLog)
open Crypto.BlsXmd.X86_64 (stable_of_platform)
variable {addr : Address} {last : Bool}

open Crypto.Kzg.G1Fft.X86_64.Session.Neg (Route restrict)
open Crypto.Keccak256 (byteLength)
structure PointCode (ctx : Context) : Prop where
  neg : ∀ r : Crypto.BlsG1Neg.X86Profiles.Image, ∀ j < byteLength (r.bytes ctx.place.adx),
    ctx.parent.protected (r.address ctx.place.adx (target ctx.place .flip) + BitVec.ofNat 64 j)
  scalar : ∀ k, ctx.place.adx = false →
    Held (Crypto.BlsG1Add.Standard.X86_64.family (target ctx.place (Packing.addition k))) ctx.parent
  adx : ∀ k, ctx.place.adx = true →
    Held (Crypto.BlsG1Add.Standard.X86_64.ADX.family (target ctx.place (Packing.addition k))) ctx.parent

inductive Points (ctx : Context) (env : Environment ctx.parent) : Nat → Cpu → Log → Cpu → Prop where
  | neg {i x e y a} (run : Crypto.BlsG1Neg.X86Profiles.LinkedSchedule ctx.place.adx
      (target ctx.place .flip) a env i x e y) : Points ctx env i x e y
  | scalar {i x e y} (k : Bool) (speed : ctx.place.adx = false)
      (run : LinkedSchedule (Crypto.BlsG1Add.Standard.X86_64.family
        (target ctx.place (Packing.addition k))) ctx.place.auth env i x e y) : Points ctx env i x e y
  | adx {i x e y} (k : Bool) (speed : ctx.place.adx = true)
      (run : LinkedSchedule (Crypto.BlsG1Add.Standard.X86_64.ADX.family
        (target ctx.place (Packing.addition k))) ctx.place.auth env i x e y) : Points ctx env i x e y

theorem negative {c : Crypto.BlsG1Neg.X86Profiles.Caller ctx.place.adx (target ctx.place .flip)}
    (accept : Contains child (Points ctx)) (text : PointCode ctx) (g : Rights ctx c.cpu)
    (full : ScopedAuthority ctx.parent c.authority) (r : Route c e t) :
    Flow ctx child c.cpu e t := by
  obtain ⟨_,_,_,p,rfl,rfl⟩ := r
  have small : ScopedAuthority ctx.parent (restrict c).authority :=
    ⟨fun q z => full.read q z.1,fun q z => full.write q z.1,fun q z => full.exec q z.1⟩
  have access := p.actual.borrowed_accesses small
  refine ⟨stable_of_platform p.actual.keeps_platform,⟨g.perm⟩,access,?_⟩
  intro env tick m same
  obtain ⟨n,way,agree⟩ := p.actual.scheduled env access text.neg tick m same
  exact ⟨n,.call (accept env (.neg way)),agree⟩

theorem pointNeg (accept : Contains child (Points ctx)) (text : PointCode ctx) (g : Rights ctx s)
    (site : Packing.Negate ctx.place l v addr s)
    (r : Route site.child e t) : Flow ctx child s (enterLog ctx.place .flip s ++ e) t := by
  have first := Flow.wrapper (child := child) g site.here.path
  apply first.append
  rw [← site.cpu]
  exact negative accept text ⟨g.perm⟩ (site.subscope g.perm) r

theorem pointAdd (accept : Contains child (Points ctx)) (text : PointCode ctx) (g : Rights ctx s)
    (r : Packing.Addition ctx.place last l v addr s e t) :
    Flow ctx child s (enterLog ctx.place (Packing.addition last) s ++ e) t := by
  cases r with
  | normal site run =>
    have first := Flow.wrapper (child := child) g site.here.path
    have path := run.path
    rw [site.cpu,site.auth] at path
    exact first.append (.linked first.next path g.perm (text.scalar last site.profile)
      (fun env {_ _ _} way => accept env (.scalar last site.profile way)))
  | fast site run =>
    have first := Flow.wrapper (child := child) g site.here.path
    have path := run.path
    rw [site.cpu,site.auth] at path
    exact first.append (.linked first.next path g.perm (text.adx last site.profile)
      (fun env {_ _ _} way => accept env (.adx last site.profile way)))

#print axioms negative
#print axioms pointNeg
#print axioms pointAdd
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
