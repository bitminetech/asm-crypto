import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationEvents
import Proofs.KzgVerifyBlobKzgProofBatch.X86DecodeFlow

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

structure Context where
  place : Entrance.Blocks.Context
  parent : BorrowScope

def code (ctx : Context) := Entrance.Native.family (Calls.bytes ctx.place.adx .verify) ctx.place.base
def gate (ctx : Context) := VerifyBlobKzgProofBatch.X86_64.Block.family (Calls.bytes ctx.place.adx .verify) ctx.place.base

abbrev Log := Events

variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

abbrev Extension (ctx : Context) := Environment ctx.parent → Nat → Cpu → Log → Cpu → Prop

inductive Scheduled (ctx : Context) (child : Extension ctx) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | wrapper {i x e y} (run : LinkedSchedule (code ctx) ctx.place.auth env i x e y) :
      Scheduled ctx child env i x e y
  | gateRun {i x e y} (run : LinkedSchedule (gate ctx) ctx.place.auth env i x e y) :
      Scheduled ctx child env i x e y
  | call {i x e y} (run : child env i x e y) :
      Scheduled ctx child env i x e y
  | append {i x e y f z} (left : Scheduled ctx child env i x e y)
      (right : Scheduled ctx child env (i + e.length) y f z) :
      Scheduled ctx child env i x (e ++ f) z

structure Rights (ctx : Context) (_s : Cpu) : Prop where
  perm : ScopedAuthority ctx.parent ctx.place.auth


open Crypto.X86_64.SHA (stablePlatform)

structure Flow (ctx : Context) (child : Extension ctx) (s : Cpu) (e : Log) (t : Cpu) : Prop where
  fixed : stablePlatform t = stablePlatform s
  next : Rights ctx t
  access : Permits ctx.parent e
  run : ∀ (env : Environment ctx.parent) (tick : Nat) (m : Mem),
    KeepsBorrowed ctx.parent s.mem.read m.read →
    ∃ out, Scheduled ctx child env tick {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed ctx.parent t.mem.read out.read

variable {child : Extension ctx}

theorem Flow.append (p : Flow ctx child s e t) (q : Flow ctx child t f u) :
    Flow ctx child s (e ++ f) u := by
  refine ⟨q.fixed.trans p.fixed,q.next,fun a hit => (List.mem_append.mp hit).elim (p.access a) (q.access a),?_⟩
  intro env tick m same
  obtain ⟨n,left,agree⟩ := p.run env tick m same
  obtain ⟨o,right,last⟩ := q.run env (tick + e.length) n agree
  exact ⟨o,.append left right,last⟩


def Contains {ctx : Context} (child piece : Extension ctx) :=
  ∀ (env : Environment ctx.parent) {i x e y}, piece env i x e y → child env i x e y


theorem Flow.linked {α : Type} {images : Crypto.X86_64.Linked.Family α} {auth : Authority}
    (g : Rights ctx s) (path : LinkedReplay images auth s e t)
    (small : ScopedAuthority ctx.parent auth) (text : Held images ctx.parent)
    (accept : ∀ env {i x y}, LinkedSchedule images auth env i x e y → child env i x e y) :
    Flow ctx child s e t := by
  refine ⟨platform path,
    ⟨g.perm⟩,path.borrowed_accesses small,?_⟩
  intro env tick m same
  obtain ⟨n,way,held⟩ := path.scheduled env small text tick m same
  exact ⟨n,.call (accept env way),held⟩


theorem Flow.wrapper (g : Rights ctx s)
    (path : LinkedReplay (code ctx) ctx.place.auth s e t) : Flow ctx child s e t := by
  refine ⟨platform path,⟨g.perm⟩,path.borrowed_accesses g.perm,?_⟩
  intro env tick m same
  obtain ⟨out,way,held⟩ := path.scheduled env g.perm
    (fun _ j hj => g.perm.exec _ (ctx.place.text.code j hj).2) tick m same
  exact ⟨out,.wrapper way,held⟩

theorem Flow.gateRun (g : Rights ctx s)
    (path : LinkedReplay (gate ctx) ctx.place.auth s e t) : Flow ctx child s e t := by
  refine ⟨platform path,⟨g.perm⟩,path.borrowed_accesses g.perm,?_⟩
  intro env tick m same
  obtain ⟨out,way,held⟩ := path.scheduled env g.perm
    (fun _ j hj => g.perm.exec _ (ctx.place.text.code j hj).2) tick m same
  exact ⟨out,.gateRun way,held⟩

theorem Flow.nil (g : Rights ctx s) : Flow ctx child s [] s := .wrapper g (.nil _)

#print axioms Flow.append
#print axioms Flow.wrapper
#print axioms Flow.gateRun
#print axioms Flow.nil
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
