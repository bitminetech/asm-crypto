import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateLoop
import Proofs.KzgVerifyCellKzgProofBatch.X86InnerFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationFlow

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

theorem coefficients (mul : Contains child (Multiplying ctx)) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx))
    (g : Rights ctx s) (run : Integrate.InnerRun ctx.place l v p a poly u i s e t) :
    Flow ctx child s e t := by
  obtain ⟨_,_,_,_,_,_,rfl,head,_,reach,_,tail,_,rfl⟩ := run.ran
  have first := Flow.wrapper (child := child) g head
  have middle := first.append (updates mul add vec first.next reach)
  exact middle.append (.wrapper middle.next tail)

theorem row
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx))
    (interp : Contains child (Interpolating ctx)) (g : Rights ctx s)
    (run : Integrate.RowRun protect ctx.place l v p a poly u i s e t) :
    Flow ctx child s e t := by
  obtain ⟨_,r,_,_,_,_,rfl,_,step,work⟩ := run.ran
  have first := Flow.wrapper (child := child) g step.path
  have middle := first.append (interpolation interp first.next step.child)
  exact middle.append (coefficients mul add vec middle.next work)

theorem completedRows
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx))
    (interp : Contains child (Interpolating ctx)) (g : Rights ctx s)
    (run : Integrate.History protect ctx.place l v p a poly u s i t e) :
    Flow ctx child s e t := by
  induction run with
  | start => exact .nil g
  | step _ next ih => exact ih.append (row mul add vec interp ih.next next)

theorem integrate
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx))
    (interp : Contains child (Interpolating ctx)) (g : Rights ctx s)
    (run : Integrate.Loop protect ctx.place l v p a poly u s e t) :
    Flow ctx child s e t := by
  cases run with
  | finish reach _ last _ =>
    have path := completedRows mul add vec interp g reach
    exact path.append (.wrapper path.next last)

#print axioms coefficients
#print axioms row
#print axioms completedRows
#print axioms integrate
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
