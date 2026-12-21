import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketFlow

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



open Crypto.BlsXmd.X86_64 (stable_of_platform)
variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

open Crypto.Baseline (Region)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
variable {child : Extension ctx} {r : Region} {v : Input} {cfg out : Address}
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

def PairCode (ctx : Context) := ∀ entry : Cpu, entry.rip = (PacketFront.target ctx .check) →
  Crypto.BlsPairingCheck.X86_64.ImageBorrow entry ctx.parent

inductive Checking (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | check {i x e y} (entry : Cpu) (pos : entry.rip = (PacketFront.target ctx .check))
      (run : Crypto.BlsPairingCheck.X86_64.ScheduledPath entry ctx.auth env i x e y) :
      Checking ctx env i x e y

theorem pairing {tr : Pairing.Trace} (accept : Contains child (Checking ctx))
    (sites : PairCode ctx) (g : Rights ctx s) (h : Pairing.Run ctx r cfg out s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @mk body _ site path _ _ =>
    have front := Flow.wrapper (child := child) g site.enter.1
    have inner : Flow ctx child site.cpu body t := by
      refine ⟨stable_of_platform path.platform,
    ⟨g.perm,g.text⟩,path.rights g.perm,?_⟩
      intro env tick m same
      obtain ⟨n,way,held⟩ := path.scheduled env g.perm (sites site.cpu site.enter.2.1) tick m same
      exact ⟨n,.call (accept env (.check site.cpu site.enter.2.1 way)),held⟩
    exact front.append inner

theorem decision {tr : Decision.Trace} {a : Batch} {rom : Rom}
    (mul : Contains child (Multiplying ctx)) (combine : Contains child (Combining ctx))
    (prep : Contains child (Preparing ctx)) (point : Contains child (PointWork ctx))
    (flip : Contains child (Flipping ctx)) (check : Contains child (Checking ctx))
    (code : PointCode ctx) (sites : PairCode ctx) (ready : Crypto.Kzg.BatchImages.Workspace.Ready r v.capacity v.blobs.size)
    (g : Rights ctx s) (h : Decision.Run ctx rom v r cfg out a s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk sums build last =>
    have first := accumulate mul combine prep point code ready g sums
    have mid := packet flip point code first.next build
    exact (first.append mid).append (pairing check sites mid.next last)

#print axioms pairing
#print axioms decision
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
