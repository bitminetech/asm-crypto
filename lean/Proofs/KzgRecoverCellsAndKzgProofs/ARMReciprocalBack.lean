import Proofs.KzgRecoverCellsAndKzgProofs.ARMReciprocalFields

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting
open Transform (Back)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State}

attribute [local irreducible] args launch

private theorem back_keep (c : Context) (z : State)
    (live : z.status = .Running) (ret : Back (Calls.entered (call) c.base z) t) :
    Keep s z → Keep s t := by
  intro k
  obtain ⟨_,stack,active,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := ret
  obtain ⟨top,kr0,kr1,kr2,kr3,kr4,kr5,kr6,kr7,kr8,kr9,last⟩ := k
  exact ⟨stack.trans top,r0.trans kr0,r1.trans kr1,r2.trans kr2,r3.trans kr3,
    r4.trans kr4,r5.trans kr5,r6.trans kr6,r7.trans kr7,r8.trans kr8,r9.trans kr9,active.trans (live.symm.trans last)⟩

theorem Ready.returned (h : Ready c s) (ret : Back (launch c s) t) :
    t.pc = resume c ∧ Keep s t := by
  have keep := (setup c s h.pc).1
  refine ⟨ret.pc.trans h.fields.2.2.2.2.1,?_⟩
  unfold launch at ret
  exact back_keep c _ (keep.2.2.2.2.2.2.2.2.2.2.2.trans h.live) ret keep

theorem Ready.stable (h : Ready c s) :
    (launch c s).mem.cells = s.mem.cells := by
  have mem := (setup c s h.pc).2.1
  unfold launch
  exact congrArg Arm64.Memory.cells mem

#print axioms Ready.returned
#print axioms Ready.stable
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting
