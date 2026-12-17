import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.BlobToPoly.ARM64

def countLiteral (base : Address) : Region := ⟨base + BitVec.ofInt 64 arm64CountDelta,8⟩

variable {s v u : State} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}

theorem Launch.parser (h : Launch s v u .parse base) (a : EntryData s b q fixed)
    (work : Working v b q q.m) (i : Fin q.cells.size)
    (input : v.readReg64 .x0 = (b.cells.item 2048 i.val).base)
    (count : v.readReg64 .x1 = (countLiteral base).base)
    (output : v.readReg64 .x2 = b.values.base)
    (image : ComputeCellsImage (CallSite.parse.target base) u)
    (literal : u.mem.read64 (countLiteral base).base = 64#64)
    (aligned : (countLiteral base).base.toNat % 8 = 0)
    (rights : AccessRights b (stack s) fixed u)
    (ret : (CallSite.parse.link base).toNat % 4 = 0)
    (live : v.status = .Running)
    (immutable : ∀ r ∈ fixedRegions (CallSite.parse.target base) u, fixed r) :
    ParseEntry b q i (stack s) fixed (CallSite.parse.target base) u := by
  have raw := ((h.stable a work.ready).transport work.ready work.payload).1
  have area : countArea u = countLiteral base := by
    rw [countArea,h.second,count]
    rfl
  refine ⟨work.ready,raw,h.pc,image,?_,by rw [area];exact aligned,
    h.first.trans input,h.third.trans output,Nat.le_trans (by decide) h.frame.room,h.frame.align,
    ?_,h.frame.inside 224 (by decide),
    h.status.trans live,immutable,rights.read,rights.write⟩
  · rw [countWord,area]
    exact literal
  · rw [h.link]
    exact ret

#print axioms Launch.parser
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
