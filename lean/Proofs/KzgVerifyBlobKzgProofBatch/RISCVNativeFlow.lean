import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPlatform
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWrapperSchedule

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

abbrev Extension (ctx : Context) := Ambient ctx.parent → Nat → Machine → CPU → Log → Machine → CPU → Prop

inductive Scheduled (ctx : Context) (child : Extension ctx) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | wrapper {i m x e n y} (run : StagesRun env i m x e n y) :
      Scheduled ctx child env i m x e n y
  | call {i m x e n y} (run : child env i m x e n y) :
      Scheduled ctx child env i m x e n y
  | append {i m x e n y f q z} (left : Scheduled ctx child env i m x e n y)
      (right : Scheduled ctx child env (i + e.length) n y f q z) :
      Scheduled ctx child env i m x (e ++ f) q z

structure Rights (ctx : Context) (s : CPU) : Prop where
  perm : Grants ctx.parent ctx.base s
  placed : ctx.profile ∈ riscvShaCalls
  text : TextImage (Calls.bytes ctx.profile) ctx.base s

open Crypto.BlsXmd.RISCV64 (Plain)
structure Flow (ctx : Context) (child : Extension ctx) (s : CPU) (e : Log) (t : CPU) : Prop where
  fixed : Plain s t
  next : Rights ctx t
  run : ∀ (env : Ambient ctx.parent) (tick : Nat) {m : Machine} {x : CPU}, Live ctx.parent m s x →
    ∃ n y, Scheduled ctx child env tick m x e n y ∧ Live ctx.parent n t y ∧
      SystemRegistersAgree m n ∧ Allowed ctx.parent e

variable {child : Extension ctx}

theorem Flow.append (p : Flow ctx child s e t) (q : Flow ctx child t f u) :
    Flow ctx child s (e ++ f) u := by
  refine ⟨p.fixed.trans q.fixed,q.next,?_⟩
  intro env tick m x live
  obtain ⟨n,y,left,now,one,head⟩ := p.run env tick live
  obtain ⟨d,z,right,last,two,tail⟩ := q.run env (tick + e.length) now
  exact ⟨d,z,.append left right,last,one.trans two,
    fun a hit => (List.mem_append.mp hit).elim (head a) (tail a)⟩

theorem Flow.wrapper (g : Rights ctx s) (path : PointArgs.Path ctx.profile ctx.base s ops t) :
    Flow ctx child s (nativeEvents ops) t := by
  have walk := Native.wrapper path g.placed g.text
  refine ⟨(platform path g.placed g.text),
    ⟨g.perm.keep walk.stable.permissions,g.placed,g.text.advance walk.stable⟩,?_⟩
  intro env tick m x live
  have h : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Realized env s (nativeEvents ops) t :=
    .regular walk g.perm
  obtain ⟨n,y,way,now,sys,held⟩ := h.run tick live
  exact ⟨n,y,.wrapper way,now,sys,held⟩

#print axioms Flow.append
#print axioms Flow.wrapper
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
