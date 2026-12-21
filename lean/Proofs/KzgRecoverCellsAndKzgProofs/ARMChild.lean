import Proofs.KzgRecoverCellsAndKzgProofs.ARMPrepare

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks

open Crypto.Baseline (Region Authority)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls
open Crypto.Kzg.BatchImages.IndexCheck.ARM64 (site dispatch target resume)
open Crypto.Kzg.BatchImages
open Crypto.KzgCellIndices.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.ChaCha20.ARM64 (execute)

def child (v : Input) (s t : State) :=
  entered (site (.recover v)) s.pc t

variable {v : Input} {l : Layout} {s t : State}

theorem Prepared.instruction (p : Prepared l v s t) :
    Crypto.ChaCha20.ARM64.execute (branch (site (.recover v))) t = child v s t :=
  call_effect (site (.recover v)) t (base := s.pc) p.pc

theorem Prepared.checker (p : Prepared l v s t) (h : Entry l v s)
    (valid : (⟨target (.recover v) s.pc,44⟩ : Region).Valid)
    (align : (stack s).body.toNat % 16 = 0)
    (code : (Crypto.KzgCellIndices.ARM64.image (target (.recover v) s.pc)).CodeLoaded (frameMem s 96)) :
    IndexCheck.ARM64.Entry l.indices (.recover v) s.pc (stack s).body (child v s t) := by
  obtain ⟨_,dest,linkEq⟩ := dispatch (.recover v) s.pc
  refine ⟨p.accepted,?_,dest,valid,p.arg,p.sp,align,linkEq,p.live,?_,p.length,?_⟩
  · change IndexCheck.Stored _ _ t.mem
    rw [p.mem]
    exact h.contents.data.indicesStored
  · change (Crypto.KzgCellIndices.ARM64.image _).CodeLoaded t.mem
    rw [p.mem]
    exact code
  · change ∀ a, l.indices.area.Contains a → t.mem.canRead a 1 = true
    rw [p.mem]
    exact h.read .indices

#print axioms Prepared.instruction
#print axioms Prepared.checker
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
