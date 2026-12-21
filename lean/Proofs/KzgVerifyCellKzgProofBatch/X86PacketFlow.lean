import Proofs.KzgVerifyCellKzgProofBatch.X86PacketRun
import Proofs.KzgVerifyCellKzgProofBatch.X86PointFlow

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

inductive Twisting (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | neg {i x e y} (c : Crypto.BlsG2Neg.X86_64.Invocation (target ctx.place .twist))
      (eq : c.callerAuthority = ctx.place.auth) (run : Crypto.BlsG2Neg.X86_64.LinkedSchedule
        (target ctx.place .twist) c.authority env i x e y) : Twisting ctx env i x e y

theorem negateTwist {c : Crypto.BlsG2Neg.X86_64.Invocation (target ctx.place .twist)}
    (accept : Contains child (Twisting ctx)) (g : Rights ctx c.cpu)
    (eq : c.callerAuthority = ctx.place.auth) (run : Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip.Serial c e) :
    Flow ctx child c.cpu e (Crypto.BlsG2Neg.X86_64.complete c.cpu) := by
  have rights : ScopedAuthority ctx.parent c.callerAuthority := eq.symm ▸ g.perm
  have small : ScopedAuthority ctx.parent c.authority :=
    ⟨fun q z => rights.read q z.1,fun q z => rights.write q z.1,fun q z => rights.exec q z.1⟩
  cases run with
  | mk path =>
    refine ⟨stable_of_platform path.actual.keeps_platform,
    ⟨g.perm⟩,path.actual.borrowed_accesses small,?_⟩
    intro env tick m same
    obtain ⟨n,way,held⟩ := path.actual.scheduled env small (fun k j hj =>
      rights.exec _ (c.callerCode _ ⟨k,Crypto.ARM64.Imported.caller_region_contains_offset _
        (c.codeExtent k) j hj⟩).2) tick m same
    exact ⟨n,.call (accept env (.neg c eq way)),held⟩

theorem twist (accept : Contains child (Twisting ctx)) (g : Rights ctx s)
    (site : Packing.Twist ctx.place l v addr s) (r : Packing.Twisted site e t) :
    Flow ctx child s (enterLog ctx.place .twist s ++ e) t := by
  have first := Flow.wrapper (child := child) g site.here.path
  apply first.append
  rw [r.path,← site.cpu]
  exact negateTwist accept ⟨g.perm⟩ site.auth r.serial

theorem packet (point : Contains child (Points ctx)) (flip : Contains child (Twisting ctx))
    (vec : Contains child (VectorSchedule ctx)) (text : PointCode ctx)
    (g : Rights ctx s) (run : Packing.Run ctx.place l v addr s e t) :
    Flow ctx child s e t := by
  cases run with
  | mk beginning build =>
    have head := Flow.wrapper (child := child) g beginning.run.1
    have start := head.append (vectors vec head.next beginning.run.2.1)
    apply start.append
    cases build with
    | mk r =>
      have neg := pointNeg point text start.next r.neg r.flipped.path
      have diff := neg.append (pointAdd point text neg.next r.difference)
      have sum := diff.append (pointAdd point text diff.next r.sum)
      simpa only [Packing.seriesLog,Packing.addition,if_true,Bool.false_eq_true,if_false,List.append_assoc]
        using sum.append (twist flip sum.next r.last r.written)

#print axioms negateTwist
#print axioms twist
#print axioms packet
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
