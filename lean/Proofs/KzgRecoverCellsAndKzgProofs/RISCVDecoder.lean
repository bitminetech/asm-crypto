import Proofs.KzgVerifyBlobKzgProof.RISCVWalk
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScreenFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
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
open Crypto.Kzg.VerifyCellKzgProofBatch (RowTrace ValidationLoop)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.KzgCellIndices.RISCV64
open Crypto.RISCV64 (run Instruction CPU.advance CPU.put)
open Entrance.Blocks (ScreenPath invoked inspected)
open Crypto.BlsG2Uncompress.RISCV64 (PolyImage)

open Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native (indexCertificate indexPlain)

inductive Decoder (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | native {i m x es n y} (run : StagesRun env i m x (nativeEvents es) n y) :
      Decoder ctx env i m x (nativeEvents es) n y

def IndexImage (v : Input) (s : CPU) :=
  TextImage instructions (Crypto.Kzg.BatchImages.IndexCheck.RISCV64.target (.recover v) s.pc) s

theorem screen (accept : Contains child (Decoder ctx)) (g : Rights ctx s) (h : IndexImage v s)
    (p : ScreenPath ctx.place v s ops t) : Flow ctx child s (nativeEvents ops) t := by
  cases p with
  | early exit => exact .wrapper g exit
  | scan entry check resume =>
    have start : Flow ctx child _ _ _ := .wrapper g entry
    have image := TextImage.advance h (wrapper entry g.text).stable
    have fixed : Plain (invoked s v) (inspected s v) := indexPlain v.indices (invoked s v)
    have mid : Flow ctx child _ _ _ := .walk start.next fixed (.poly image indexCertificate check)
      (fun env {_ _ _ _ _} run => accept env (.native run))
    simpa only [nativeEvents,List.map_append] using
      (start.append mid).append (.wrapper mid.next resume)

theorem cell {args : Events} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Entrance.Rows.Visit ctx.place l v u ys s ops args body t) :
    Flow ctx child s (nativeEvents ops ++ nativeEvents args ++ nativeEvents body) t := by
  have guard := Flow.wrapper (child := child) g h.guardPath
  have front := guard.append (.wrapper guard.next h.prefixRun)
  have walk := Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages.parse_walk h.result.path
    (fun j => ⟨h.invoke.site.images j,h.invoke.site.executable j⟩)
  exact front.append (.walk front.next ⟨h.result.fixed 3 (by decide),h.result.fixed 4 (by decide)⟩
    walk (fun env {_ _ _ _ _} run => accept env (.native run)))

#print axioms cell
#print axioms screen
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
