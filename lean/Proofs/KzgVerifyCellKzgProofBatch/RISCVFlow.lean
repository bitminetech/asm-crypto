import Proofs.KzgVerifyCellKzgProofBatch.RISCVPlatform
import Proofs.KzgVerifyCellKzgProofBatch.RISCVChain
import Proofs.KzgVerifyCellKzgProofBatch.RISCVValidationEvents

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

structure Context where
  place : Entrance.Blocks.Context
  parent : BorrowScope
  permissions : Addr → Option Arm64.Perm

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
  domain : s.mem.perm = ctx.permissions
  perm : Grants ctx.parent ctx.place.base s
  text : TextImage (Calls.bytes .verify) ctx.place.base s

theorem Rights.advance (g : Rights ctx s) (st : Crypto.BlsG2Uncompress.RISCV64.Stable s t) :
    Rights ctx t :=
  ⟨st.permissions.trans g.domain,g.perm.keep st.permissions,g.text.advance st⟩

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

theorem Flow.wrapper (g : Rights ctx s) (path : Entrance.Blocks.Path ctx.place s ops t) :
    Flow ctx child s (nativeEvents ops) t := by
  have walk := Native.wrapper path g.text
  refine ⟨(platform path g.text),
    g.advance walk.stable,?_⟩
  intro env tick m x live
  have h : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Realized env s (nativeEvents ops) t :=
    .regular walk g.perm
  obtain ⟨n,y,way,now,sys,held⟩ := h.run tick live
  exact ⟨n,y,.wrapper way,now,sys,held⟩

def Contains {ctx : Context} (child piece : Extension ctx) :=
  ∀ (env : Ambient ctx.parent) {i m x e n y}, piece env i m x e n y → child env i m x e n y

theorem Flow.walk (g : Rights ctx s) (fixed : Crypto.BlsXmd.RISCV64.Plain s t) (path : Walk s ops t)
    (accept : ∀ env {i m x n y}, StagesRun env i m x (nativeEvents ops) n y →
      child env i m x (nativeEvents ops) n y) :
    Flow ctx child s (nativeEvents ops) t := by
  refine ⟨fixed,g.advance path.stable,?_⟩
  intro env tick m x live
  have h : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Realized env s (nativeEvents ops) t :=
    .regular path g.perm
  obtain ⟨n,y,way,now,sys,held⟩ := h.run tick live
  exact ⟨n,y,.call (accept env way),now,sys,held⟩


theorem Flow.nil (g : Rights ctx s) : Flow ctx child s [] s :=
  Flow.wrapper g (.nil _)

#print axioms Rights.advance
#print axioms Flow.append
#print axioms Flow.wrapper
#print axioms Flow.walk
#print axioms Flow.nil
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
