import Proofs.KzgRecoverCellsAndKzgProofs.ARMFactorFields

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Transform (Back)

variable {c : Context} {b : Step} {s t : State}

theorem Keep.trans {s t u : State} (h : Keep s t) (g : Keep t u) : Keep s u := by
  unfold Keep at *
  grind

attribute [local irreducible] args launch

private theorem back_keep (c : Context) (b : Step) (z : State)
    (live : z.status = .Running) (ret : Back (Calls.entered (call b) c.base z) t) :
    Keep z t := by
  obtain ⟨_,stack,active,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := ret
  exact ⟨stack,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,active.trans live.symm⟩

theorem Ready.returned (h : Ready c b s) (ret : Back (launch c b s) t) :
    t.pc = resume c b ∧ Keep s t := by
  have keep := (setup c b s h.pc).1
  refine ⟨ret.pc.trans h.fields.2.2.2.2.1,keep.trans ?_⟩
  unfold launch at ret
  exact back_keep c b _ (keep.2.2.2.2.2.2.2.2.2.2.2.trans h.live) ret

theorem Ready.stable (h : Ready c b s) :
    (launch c b s).mem.cells = s.mem.cells := by
  have mem := (setup c b s h.pc).2.1
  unfold launch
  exact congrArg Arm64.Memory.cells mem

#print axioms Keep.trans
#print axioms Ready.returned
#print axioms Ready.stable
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall
