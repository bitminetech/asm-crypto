import Proofs.KzgVerifyCellKzgProofBatch.X86PacketPair
import Proofs.KzgVerifyCellKzgProofBatch.X86PacketFlow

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

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

open Crypto.Kzg.BatchImages (CellRoutine)

def PairCode (ctx : Context) := ∀ entry : Cpu, entry.rip = CellRoutine.target Finish.site ctx.place.base →
  Crypto.BlsPairingCheck.X86_64.ImageBorrow entry ctx.parent

inductive Checking (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | check {i x e y a} (entry : Cpu) (pos : entry.rip = CellRoutine.target Finish.site ctx.place.base)
      (run : Crypto.BlsPairingCheck.X86_64.ScheduledPath entry a env i x e y) :
      Checking ctx env i x e y

theorem check (point : Contains child (Points ctx)) (flip : Contains child (Twisting ctx))
    (vec : Contains child (VectorSchedule ctx)) (accept : Contains child (Checking ctx))
    (text : PointCode ctx) (sites : PairCode ctx) (g : Rights ctx s)
    (run : Packing.Complete ctx.place l v u s e t) : Flow ctx child s e t := by
  cases run with
  | @mk xs ys t y call build args _ path result _ _ =>
    have first := packet point flip vec text g build
    have second := first.append (.wrapper first.next args.here.path)
    have small := args.subscope g.perm
    apply second.append
    rw [← args.cpu]
    refine ⟨stable_of_platform path.platform,⟨g.perm⟩,path.rights small,?_⟩
    intro env tick m same
    obtain ⟨n,way,held⟩ := path.scheduled env small (sites call.cpu call.pc) tick m same
    exact ⟨n,.call (accept env (.check call.cpu call.pc way)),held⟩

#print axioms check
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
