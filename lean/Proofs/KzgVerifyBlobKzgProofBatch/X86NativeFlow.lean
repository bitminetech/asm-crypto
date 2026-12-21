import Proofs.KzgVerifyBlobKzgProofBatch.X86Platform
import Proofs.KzgVerifyBlobKzgProofBatch.X86WrapperSchedule

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)

abbrev Log := Events

variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

abbrev Extension (ctx : Context) := Environment ctx.parent → Nat → Cpu → Log → Cpu → Prop

inductive Scheduled (ctx : Context) (child : Extension ctx) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | wrapper {i x e y} (run : LinkedSchedule (code ctx) ctx.auth env i x e y) :
      Scheduled ctx child env i x e y
  | call {i x e y} (run : child env i x e y) :
      Scheduled ctx child env i x e y
  | append {i x e y f z} (left : Scheduled ctx child env i x e y)
      (right : Scheduled ctx child env (i + e.length) y f z) :
      Scheduled ctx child env i x (e ++ f) z

structure Rights (ctx : Context) (_s : Cpu) : Prop where
  perm : ScopedAuthority ctx.parent ctx.auth
  text : CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth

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

theorem Flow.wrapper (g : Rights ctx s) (path : LinkedReplay (code ctx) ctx.auth s ops t) :
    Flow ctx child s ops t := by
  obtain ⟨access,run⟩ := Native.wrapper (ctx := ctx) path g.perm g.text
  refine ⟨(platform path),
    ⟨g.perm,g.text⟩,access,?_⟩
  intro env tick m same
  obtain ⟨out,way,held⟩ := run env tick m same
  exact ⟨out,.wrapper way,held⟩

#print axioms Flow.append
#print axioms Flow.wrapper
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
