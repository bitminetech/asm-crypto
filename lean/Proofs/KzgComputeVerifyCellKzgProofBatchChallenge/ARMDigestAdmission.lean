import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

variable {s v u : State} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}
  {es : Array CellChallenge.Entry}

theorem Launch.transcript (h : Launch s v u .hash base) (_a : EntryData s b q fixed)
    (data : Transcript.Loaded b q es v.mem (v.readReg64 .x0) (v.readReg64 .x1) (v.readReg64 .x2)) :
    Transcript.Loaded b q es u.mem (u.readReg64 .x0) (u.readReg64 .x1) (u.readReg64 .x2) := by
  rw [h.first,h.second,h.third,h.memory]
  exact data

theorem Launch.digest (h : Launch s v u .hash base) (a : EntryData s b q fixed)
    (data : Transcript.Loaded b q es v.mem (v.readReg64 .x0) (v.readReg64 .x1) (v.readReg64 .x2))
    (align : (CallSite.hash.target base).toNat % 16 = 0)
    (ret : (CallSite.hash.link base).toNat % 4 = 0)
    (live : v.status = .Running) :
    HashEntry b q es (CallSite.hash.target base) u := by
  have d := h.transcript a data
  refine ⟨d,h.pc,align,Nat.le_trans (by decide) h.frame.room,h.frame.align,by rw [h.link];exact ret,
    h.status.trans live⟩

#print axioms Launch.digest
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
