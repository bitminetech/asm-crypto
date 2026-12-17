import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HashPair
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.HashEntry

open Crypto.Baseline (Address Region CallAccess)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.P256.ModAdd.X86_64 (readLimbs)

variable {base : Address} {image : Image}

theorem guard_scope (c : Enough image base) : c.scope = entryScope image base c.toEntry := by
  have h := c.ready
  have sf : frame (guarded c.cpu) = frame c.cpu := by unfold frame; rw [h.stack]
  have link : returnSlot (guarded c.cpu) = returnSlot c.cpu := by unfold returnSlot; rw [h.stack]
  have cr : codeRegions image (base + 64#64) (guarded c.cpu) = entryRegions image base c.cpu := by
    unfold codeRegions; rw [h.work,link]; rfl
  change CellChallenge.scope c.request (codeRegions image (base + 64#64) (guarded c.cpu))
    ((guarded c.cpu).regs.get .rdi) ((guarded c.cpu).regs.get .rdx) (frame (guarded c.cpu)) = _
  rw [sf,cr,h.result,h.work]
  rfl

variable {c : Enough image base} {env : c.Environment}
    {events : List Crypto.X86_64.Event} {out : X86.Cpu}
    (run : Run c env events out)
include run

theorem hash_bytes :
    EthLib.Base.ByteOrder.toLE 32 (readLimbs out.mem (c.cpu.regs.get .rdx)).value =
      CellChallenge.referenceBytes c.args.commitments c.args.entries := by
  rw [CellChallenge.ethLib_bytes]
  exact run.result.value

theorem outer_access {b : Buffers} {stack : Region} {fixed : Region → Prop}
    (route : Delegated (ownership b stack fixed) (entryScope image base c.toEntry)) :
    ∀ e ∈ events, CallAccess (ownership b stack fixed) (eventAccess e) := by
  rw [← guard_scope c] at route
  exact fun e he => route.widen (run.allowed e he)

#print axioms guard_scope
#print axioms hash_bytes
#print axioms outer_access
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.HashEntry
