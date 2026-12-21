import Proofs.KzgVerifyImpl.RISCVFixed
import Proofs.KzgVerifyImpl.RISCVAmbient
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearFlow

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

open Crypto.Baseline (Region)
open Crypto.Kzg.G1Fft.RISCV64.Session.Canonical (Serial)

variable {child : Extension ctx} {r : Region} {n i : Nat}

inductive Preparing (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | neg {i m x e n y s} (serial : Negate.Path ctx s e)
      (run : StagesRun env i m x (nativeEvents e) n y) : Preparing ctx env i m x (nativeEvents e) n y
  | canon {i m x e n y t} (v : Crypto.Kzg.FrCanonical.RISCV64.Invocation (Canonical.target ctx))
      (serial : Serial v e t) (run : StagesRun env i m x (nativeEvents e) n y) :
      Preparing ctx env i m x (nativeEvents e) n y

theorem negateScalar (accept : Contains child (Preparing ctx)) (g : Rights ctx s)
    (site : Negate.Site ctx r n i s) (run : Negate.Path ctx s ops) :
    Flow ctx child s (nativeEvents ops) (Negate.out s) := by
  have img : TextImage Crypto.KzgFrNeg.riscvInstructions (Negate.target ctx) s :=
    ⟨site.access.code,site.access.executable⟩
  have path := Walk.poly img Crypto.Kzg.VerifyImpl.RISCV64.Stages.negate_image run
  exact .walk g ⟨Crypto.KzgFrNeg.RISCV64.native_registers s 3 (by decide),
    Crypto.KzgFrNeg.RISCV64.native_registers s 4 (by decide)⟩ path (fun env {_ _ _ _ _} way => accept env (.neg run way))

theorem canonicalScalar {v : Crypto.Kzg.FrCanonical.RISCV64.Invocation (Canonical.target ctx)}
    (accept : Contains child (Preparing ctx)) (g : Rights ctx v.cpu)
    (run : Serial v ops t) :
    Flow ctx child v.cpu (nativeEvents ops) t := by
  have path := Crypto.Kzg.VerifyImpl.RISCV64.Stages.canon_walk v run.path
  have fixed : Crypto.BlsXmd.RISCV64.Plain v.cpu t := by
    obtain ⟨_,_,_,_,_,rfl⟩ := run.path
    exact Crypto.Kzg.VerifyImpl.RISCV64.Stages.canonical_fixed v
  exact .walk g fixed path (fun env {_ _ _ _ _} way => accept env (.canon v run way))

theorem prepareDifference {tr : Delta.PrepTrace} (accept : Contains child (Preparing ctx))
    (g : Rights ctx s) (h : Delta.Prepare ctx r n i s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | @mk e f _ _ setup ready negRun _ canonRun =>
    have front := Flow.wrapper (child := child) g setup.first.enter.1
    have one : Flow ctx child setup.first.cpu (nativeEvents e) setup.mid := by
      rw [setup.returned]
      exact negateScalar accept front.next setup.first.site negRun
    have mid := Flow.wrapper (child := child) one.next setup.second.enter.1
    have two := canonicalScalar (v := setup.second.site.child ready) accept mid.next canonRun
    simpa only [Delta.PrepTrace.observations,nativeEvents,List.map_append] using
      ((front.append one).append mid).append two

#print axioms negateScalar
#print axioms canonicalScalar
#print axioms prepareDifference
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
