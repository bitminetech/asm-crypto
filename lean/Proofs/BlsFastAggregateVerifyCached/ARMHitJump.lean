import Proofs.BlsFastAggregateVerifyCached.ARMReport

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Arm64 (Instr)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (instructionObservation)
open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Wrapper (returnEvents)
theorem skip_checked : checkStraightLine (routineImage arm64Instructions) 404 [.b 132#64] = true := by decide +kernel

theorem skip_replay {base : Address} (s : State)
    (pc : s.pc = base + 404#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [⟨base+404#64,base+536#64,s.sp,s.sp,[]⟩]
      (s.setPC (base+536#64)) := by
  have run : runDecoded [.b 132#64] s = s.setPC (base+536#64) := by
    change s.setPC (s.pc + 132#64) = _
    rw [pc,BitVec.add_assoc]
    rfl
  have ok : (runDecoded [.b 132#64] s).status = .Running := by rw [run];exact live
  obtain ⟨events,path⟩ := fragment_replay skip_checked pc loaded ok
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted skip_checked)
  rw [replay_observes path,run] at linked
  have trace : instructionObservation (.b 132#64) s =
      ⟨base+404#64,base+536#64,s.sp,s.sp,[]⟩ := by
    simp (config := {decide := true}) [instructionObservation,Crypto.ARM64.Imported.dataAccesses,
      Arm64.execInstWithSvc,State.setPC,pc,BitVec.add_assoc]
  rw [← trace]
  exact linked

#print axioms skip_checked
#print axioms skip_replay

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
