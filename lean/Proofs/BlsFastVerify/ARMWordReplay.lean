import Proofs.BlsFastVerify.ARMWords

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastVerify.ARM64.Wrapper

open Crypto.BlsFastVerify.Image
open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


def writeEvents (pc sp dest : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[⟨true,dest,8⟩]⟩]

theorem write_events (s : State)
    (write : s.mem.canWrite (writeDest s) 8 = true) :
    decodedEvents (writeOp) s = writeEvents s.pc s.sp (writeDest s) := by
  simp (config := {decide := true}) [writeDest,State.readReg64,Arm64.RegFile.read] at write
  simp (config := {decide := true}) [writeOp,writeDest,writeEvents,clear,
      decodedEvents,instructionObservation,Crypto.ARM64.Imported.dataAccesses,
      Arm64.execInstWithSvc,Arm64.execStr,Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,
      State.setMem,State.readReg64,State.advancePC,
      Arm64.RegFile.read,write]

theorem write_linked {base : Address} (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (writeOffset))
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (write : s.mem.canWrite (writeDest s) 8 = true) :
    LinkedExecution (imageAt base) s (writeEvents s.pc s.sp (writeDest s)) (updated s) := by
  have running : (runDecoded (writeOp) s).status = .Running := by
    rw [write_effect s write]
    exact live
  obtain ⟨_,path⟩ := fragment_replay (write_checked) pc loaded running
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted (write_checked))
  rw [replay_observes path,write_events s write,write_effect s write] at linked
  exact linked

#print axioms write_events
#print axioms write_linked

end Crypto.BlsFastVerify.ARM64.Wrapper
