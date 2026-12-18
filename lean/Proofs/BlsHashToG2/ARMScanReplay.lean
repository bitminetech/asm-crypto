import Proofs.BlsHashToG2.ARMBranches

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsG1Double.ARM64 (compare)

theorem scan_replay {base : Address} (s : State) (pc : s.pc = base+104#64)
    (image : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (reads : ∀ i : Fin 12, s.mem.canRead
      (s.readReg64 .x23 + 1608#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true) :
    LinkedExecution (imageAt base) s (decodedEvents scan s) (scanned s) ∧
    (decodedEvents scan s).length = 20 := by
  obtain ⟨effect,trace⟩ := scan_effect s reads
  obtain ⟨events,path⟩ := fragment_replay scan_shape pc image (effect.live.trans live)
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted scan_shape)
  rw [replay_observes path] at linked
  exact ⟨linked,by rw [trace]; rfl⟩

def zEvents (pc sp : Address) (zero : Bool) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc + (if zero then 104#64 else 8#64),sp,sp,[]⟩]

theorem z_replay {base : Address} (s : State) (pc : s.pc = base+184#64)
    (image : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (zEvents s.pc s.sp (s.readReg64 .x9 == 0#64)) (zNext s) := by
  have done : (runDecoded zCheck s).status = .Running := by rw [route_z];exact live
  obtain ⟨events,path⟩ := fragment_replay z_checked pc image done
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted z_checked)
  have trace : decodedEvents zCheck s = zEvents s.pc s.sp (s.readReg64 .x9 == 0#64) := by
    change ([⟨s.pc,s.pc + 4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+4#64,(runDecoded zCheck s).pc,s.sp,(runDecoded zCheck s).sp,[]⟩] : List InstructionObservation) = _
    rw [route_z]
    simp only [zNext,zEvents,beq_iff_eq]
    rfl
  rw [replay_observes path,trace,route_z] at linked
  exact linked

#print axioms scan_replay
#print axioms z_replay

end Crypto.BlsHashToG2.ARM64.Stages
