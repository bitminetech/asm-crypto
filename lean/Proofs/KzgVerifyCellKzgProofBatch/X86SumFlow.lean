import Proofs.KzgVerifyCellKzgProofBatch.X86VectorFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86SumLoop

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


open Crypto.P256.ModAdd.X86_64 (ScheduledExecution Replay)
open Crypto.BlsXmd.X86_64 (stable_of_platform)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrAdd.X86_64 (Invocation)
open private schedule_owned from Proofs.KzgFrAdd.X86Equal
variable {a : Values} {i : Nat}

inductive Adding (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | add {i x e y} (run : ScheduledExecution Crypto.Kzg.FrAdd.x86Instructions
      (Entrance.Sum.target ctx.place) ctx.place.auth env i x e y) : Adding ctx env i x e y

theorem addition (accept : Contains child (Adding ctx)) (g : Rights ctx s)
    (c : Invocation (Entrance.Sum.target ctx.place)) (auth : c.authority = ctx.place.auth)
    (run : Replay Crypto.Kzg.FrAdd.x86Instructions (Entrance.Sum.target ctx.place) ctx.place.auth s
      Crypto.Kzg.FrAdd.X86_64.program e t) : Flow ctx child s e t := by
  have allowed := run.borrowed_accesses g.perm
  refine ⟨stable_of_platform (Crypto.Kzg.FrAdd.X86_64.Replay.keeps_platform run),⟨g.perm⟩,allowed,?_⟩
  intro env tick m same
  have text := c.codeAccess
  rw [auth] at text
  have held (j : Nat) (hj : j < Crypto.Keccak256.byteLength Crypto.Kzg.FrAdd.x86Instructions) :
      ctx.parent.protected (Entrance.Sum.target ctx.place + BitVec.ofNat 64 j) := by
    have size : Crypto.Keccak256.byteLength Crypto.Kzg.FrAdd.x86Instructions = 104 := by decide +kernel
    rw [size] at hj
    exact g.perm.exec _ (text _ (caller_region_contains_offset _ c.codeExtent j hj)).2
  obtain ⟨n,way,agree⟩ := schedule_owned run env allowed held tick m same
  exact ⟨n,.call (accept env (.add way)),agree⟩

theorem sumPrefix (accept : Contains child (Adding ctx)) (vec : Contains child (VectorSchedule ctx))
    (g : Rights ctx s) (r : Entrance.Sum.Reach ctx.place l v p a u s i t e) : Flow ctx child s e t := by
  induction r with
  | start => exact .nil g
  | step _ turn ih =>
    have enter := ih.append (.wrapper ih.next turn.head)
    have run := enter.append (addition accept enter.next turn.site.child turn.site.authority turn.add.replay)
    obtain ⟨_,_,eq,prep,walk⟩ := turn.store
    rw [eq,← List.append_assoc]
    have head := run.append (.wrapper run.next prep)
    have store := head.append (vectors vec head.next walk)
    exact store.append (.wrapper store.next turn.tail)

theorem sums (accept : Contains child (Adding ctx)) (vec : Contains child (VectorSchedule ctx))
    (g : Rights ctx s) (r : Entrance.Sum.Loop ctx.place l v p a u s e t) : Flow ctx child s e t := by
  cases r with
  | finish reach _ last _ =>
    have middle := sumPrefix accept vec g reach
    exact middle.append (.wrapper middle.next last)

#print axioms addition
#print axioms sumPrefix
#print axioms sums
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
