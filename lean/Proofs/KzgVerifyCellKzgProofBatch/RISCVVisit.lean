import Proofs.KzgVerifyCellKzgProofBatch.RISCVFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVRebasePoint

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
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.BlsClearCofactor.RISCV64 (Included)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (Event scopeAt)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (row)
open Crypto.RISCV64 (MemorySchedule)
variable {env : Ambient ctx.parent} {tick : Nat} {m n q : Machine} {x y z : CPU}
    {r : PointRow} {es : List Event}

structure Visit (ctx : Context) (child : Extension ctx) (env : Ambient ctx.parent)
    (tick : Nat) (m : Machine) (s x : CPU) (e : Log) (n : Machine) (t y : CPU) : Prop where
  path : Scheduled ctx child env tick m x e n y
  live : Live ctx.parent n t y
  system : SystemRegistersAgree m n
  access : Allowed ctx.parent e
  rights : Rights ctx t
  fixed : Crypto.BlsXmd.RISCV64.Plain s t

theorem Visit.append (a : Visit ctx child env tick m s x e n t y)
    (b : Visit ctx child env (tick + e.length) n t y f q u z) :
    Visit ctx child env tick m s x (e ++ f) q u z :=
  ⟨.append a.path b.path,b.live,a.system.trans b.system,
    fun op hit => (List.mem_append.mp hit).elim (a.access op) (b.access op),b.rights,a.fixed.trans b.fixed⟩

theorem Flow.visit (h : Flow ctx child s e t) (env : Ambient ctx.parent) (tick : Nat)
    (live : Live ctx.parent m s x) : ∃ n y, Visit ctx child env tick m s x e n t y := by
  obtain ⟨n,y,run,now,sys,access⟩ := h.run env tick live
  exact ⟨n,y,run,now,sys,access,h.next,h.fixed⟩

theorem Visit.follow (a : Visit ctx child env tick m s x e n t y) (b : Flow ctx child t f u) :
    ∃ d z, Visit ctx child env tick m s x (e ++ f) d u z := by
  obtain ⟨_,_,next⟩ := b.visit env (tick + e.length) a.live
  exact ⟨_,_,a.append next⟩

theorem Visit.nil (g : Rights ctx s) (live : Live ctx.parent m s x) :
    ∃ d z, Visit ctx child env tick m s x [] d s z :=
  (Flow.nil g).visit env tick live

#print axioms Visit.append
#print axioms Flow.visit
#print axioms Visit.follow
#print axioms Visit.nil
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
