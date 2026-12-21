import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleRun
import Proofs.KzgVerifyCellKzgProofBatch.X86EvaluationFlow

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
open EthLib.Cryptography.Bls (Fr)
variable {a : Values} {poly : Array CosetEvals} {protect : Address → Prop} {i : Nat}

inductive Exponentiating (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | pow {i x e y} (run : Crypto.Kzg.FrPow.X86_64.LinkedSchedule
      (Scale.powBase ctx.place) ctx.place.auth env i x e y) : Exponentiating ctx env i x e y

theorem exponentiate {r : Scale.Request ctx.place s} (accept : Contains child (Exponentiating ctx))
    (g : Rights ctx (Scale.entered ctx.place s)) (power : Scale.PowerRun r e) :
    Flow ctx child (Scale.entered ctx.place s) e (Scale.powered ctx.place s) := by
  have path := power.path
  have grant : ScopedAuthority ctx.parent r.child.authority := r.auth.symm ▸ g.perm
  refine ⟨path.keeps_platform,⟨g.perm⟩,path.borrowed_accesses g.perm,?_⟩
  intro env tick m same
  obtain ⟨n,way,agree⟩ := path.scheduled env g.perm
    (fun w j hj => grant.exec _ (r.child.codeAccess w j hj).2)
    (fun j hj => grant.exec _ (r.child.productAccess j hj).2) tick m same
  exact ⟨n,.call (accept env (.pow way)),agree⟩

theorem scaleTurn (pow : Contains child (Exponentiating ctx)) (mul : Contains child (Multiplying ctx))
    (g : Rights ctx s) (r : Scale.Turn ctx.place l v p a poly u i s e) :
    Flow ctx child s e (Scale.next ctx.place s) := by
  obtain ⟨_,_,_,_,_,_,rfl,head,power,mid,product,tail⟩ := r.ran
  have first := Flow.wrapper (child := child) g head
  have second := first.append (exponentiate pow first.next power)
  have args := second.append (.wrapper second.next mid)
  have work := args.append (multiplyAt mul args.next r.site.authority r.site.machine product)
  exact work.append (.wrapper work.next tail)

theorem scaleHistory (pow : Contains child (Exponentiating ctx)) (mul : Contains child (Multiplying ctx))
    (g : Rights ctx s) (r : Scale.History ctx.place l v p a poly u s i t e) :
    Flow ctx child s e t := by
  induction r with
  | start => exact .nil g
  | step _ step ih => exact ih.append (scaleTurn pow mul ih.next step)

theorem scale (pow : Contains child (Exponentiating ctx)) (mul : Contains child (Multiplying ctx))
    (g : Rights ctx s) (r : Scale.Execution ctx.place l v p a poly u s e t) :
    Flow ctx child s e t := by
  obtain ⟨_,_,rfl,head,_,loop⟩ := r.ran
  have first := Flow.wrapper (child := child) g head
  cases loop with
  | finish reach _ last _ =>
    have work := scaleHistory pow mul first.next reach
    exact first.append (work.append (.wrapper work.next last))

#print axioms exponentiate
#print axioms scaleTurn
#print axioms scaleHistory
#print axioms scale
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
