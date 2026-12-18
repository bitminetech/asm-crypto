import Proofs.BlsAggregate.ARMPrologue
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem)
set_option maxRecDepth 17000
set_option maxHeartbeats 3600000

def readEvents (pc sp p : Address) (empty : Bool) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[⟨false,p+8#64,8⟩,⟨false,p+16#64,8⟩]⟩,
   ⟨pc+4#64,pc + (if empty then 224#64 else 8#64),sp,sp,[]⟩]

theorem read_events (s : State)
    (lo : s.mem.canRead (s.readReg64 .x19 + 8#64) 8 = true)
    (hi : s.mem.canRead (s.readReg64 .x19 + 16#64) 8 = true) :
    decodedEvents [loadHeader,emptyGate] s =
      readEvents s.pc s.sp (s.readReg64 .x19) (decide (s.mem.read64 (s.readReg64 .x19+16#64) = 0#64)) := by
  have load := load_header s lo hi
  have gate := empty_step (headerState s)
  unfold execute at load gate
  simp only [decodedEvents,instructionObservation,load,gate]
  simp (config := {decide := true}) [loadHeader,emptyGate,readEvents,dataAccesses,Arm64.evalAddrMode,
    Arm64.MemWidth.bytes,headerState,State.advancePC,State.setPC,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc]
  split <;> rfl

def captureEvents (pc sp base : Address) (empty : Bool) :=
  initialEvents pc sp ++ readEvents (pc+40#64) (sp-960#64) base empty

theorem capture_observations (s : State)
    (intact : Header.read (frameMem s 96#64) (listBase s) = header s)
    (aligned : s.spAligned = true) (fa : (s.sp - 96#64) &&& 15#64 = 0#64)
    (w : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (lo : (frameMem s 96#64).canRead (listBase s + 8#64) 8 = true)
    (hi : (frameMem s 96#64).canRead (listBase s + 16#64) 8 = true) :
    decodedEvents capture s = captureEvents s.pc s.sp (listBase s) (decide ((header s).count = 0)) := by
  have h := initial_effect s aligned fa w
  have p : (runDecoded initial s).readReg64 .x19 = listBase s := h.source
  rw [capture_bytes,decodedEvents_append,initial_observations s aligned fa w,
    read_events _ (by rw [p,h.memory];exact lo) (by rw [p,h.memory];exact hi),
    p,h.pc,h.stack,h.memory]
  simp only [captureEvents,Header.is_empty,intact]

#print axioms read_events
#print axioms capture_observations

end Crypto.BlsAggregate.ARM64
