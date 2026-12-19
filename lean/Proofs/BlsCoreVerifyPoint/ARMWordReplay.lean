import Proofs.BlsCoreVerifyPoint.ARMWords

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.ARM64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_state)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


def writeEvents (header : Bool) (pc sp dest : Address) : List InstructionObservation :=
  if header then [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[⟨true,dest,8⟩]⟩]
  else [⟨pc,pc+4#64,sp,sp,[⟨true,dest,8⟩]⟩]

theorem write_events (header : Bool) (s : State)
    (write : s.mem.canWrite (writeDest header s) 8 = true) :
    decodedEvents (writeOp header) s = writeEvents header s.pc s.sp (writeDest header s) := by
  cases header <;>
    simp (config := {decide := true}) [writeDest,State.readReg64,Arm64.RegFile.read] at write <;>
    simp (config := {decide := true}) [writeOp,writeDest,writeEvents,clear,pairArgs,
      decodedEvents,instructionObservation,Crypto.ARM64.Imported.dataAccesses,
      Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.execStr,Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,
      State.setMem,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
      Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc,write]

theorem write_linked {base : Address} (header : Bool) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (writeOffset header))
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (write : s.mem.canWrite (writeDest header s) 8 = true) :
    LinkedExecution (imageAt base) s (writeEvents header s.pc s.sp (writeDest header s)) (updated header s) := by
  have running : (runDecoded (writeOp header) s).status = .Running := by
    rw [write_effect header s write]
    cases header <;> exact live
  obtain ⟨_,path⟩ := fragment_replay (write_checked header) pc loaded running
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted (write_checked header))
  rw [replay_observes path,write_events header s write,write_effect header s write] at linked
  exact linked

#print axioms write_events
#print axioms write_linked

end Crypto.BlsCoreVerifyPoint.ARM64.Wrapper
