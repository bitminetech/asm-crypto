import Proofs.RISCV64.Generated.SailKzgBitReversalDecode
import Proofs.KzgVerifyCellKzgProofBatch.RISCVRootsFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVDecoder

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

open Crypto.KzgBitReversal.RISCV64
open Crypto.Poly1305.RISCV64 (Replay execute execute_append)
open Crypto.BlsG2Uncompress.RISCV64 (PolyImage)
open Crypto.KzgBitReversal (riscvInstructions)
open Entrance.Expansion (target)

def ReversalCode (ctx : Context) :=
  ∀ {s}, Rights ctx s →
    s.mem.canExec (target ctx.place .reverse) (Crypto.Keccak256.byteLength riscvInstructions + 2) = true

theorem reversalImage : PolyImage riscvInstructions where
  valid := by decide +kernel
  decode := by
    intro m idx profile fits
    apply kzgbitreversalDecodeAtStarts m profile idx
    rw [show checkedKzgBitReversalStarts = List.range riscvInstructions.length from (by decide +kernel)]
    exact List.mem_range.mpr fits
  packed := by decide +kernel

theorem polyResult {bytes base code} (path : Replay bytes base s code ops t) : t = execute code s := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih

theorem reversalFixed {bits stride base}
    (path : Replay riscvInstructions base s (callCode bits stride) ops t) : Plain s t := by
  rw [polyResult path,callCode,execute_append]
  exact ⟨(invocation_registers _ _ _ 3 (by decide)).trans
      ((entered_state s).2.2.1 _ (by decide) (by decide)),
    (invocation_registers _ _ _ 4 (by decide)).trans
      ((entered_state s).2.2.1 _ (by decide) (by decide))⟩

theorem expansion (accept : Contains child (Generating ctx)) (other : Contains child (Decoder ctx))
    (win : RootWindows ctx) (rev : ReversalCode ctx) (g : Rights ctx s)
    (h : Entrance.Expansion.Run ctx.place s ops t) : Flow ctx child s (nativeEvents ops) t := by
  cases h with
  | @done xs events ys body mid out j k first second =>
    have start := Flow.wrapper (child := child) g first.path
    have ran := start.append (generate accept win start.next j.call first.body.path)
    have args := ran.append (.wrapper ran.next second.path)
    rw [← k.machine] at args
    have image := TextImage.mk k.call.image (rev args.next)
    have path := second.body.path
    have finish : Flow ctx child _ _ _ := .walk args.next (reversalFixed path)
      (.poly image reversalImage path) (fun env {_ _ _ _ _} run => other env (.native run))
    simpa only [nativeEvents,List.map_append] using args.append finish

#print axioms reversalImage
#print axioms polyResult
#print axioms reversalFixed
#print axioms expansion
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
