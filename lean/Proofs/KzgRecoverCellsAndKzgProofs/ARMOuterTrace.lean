import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

theorem readEvents (s : State) (hi : s.mem.canRead (Control.place s + 1016#64) 8 = true) :
    events .test s = observations s.pc s.sp (run .test s).pc
      [[],load (Control.place s + 1016#64),[]] := by
  simp [Control.place,State.readReg64,RegFile.read,BitVec.add_assoc] at hi
  simp (config := {decide := true}) [events,run,code,runDecoded,Control.place,execInstWithSvc,
    decodedEvents,instructionObservation,dataAccesses,observations,load,execAddSubShift,execLdr,
    execAddSubImm,addWithCarry64_add,evalAddSub,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,State.advancePC,State.setPC,State.setPState,
    RegFile.read,RegFile.write,BitVec.add_assoc,hi]
  all_goals split <;> rfl

structure Access (c : Context) (b : Block) (s : State) : Prop where
  image : Installed c s
  grants : Grants c b s

theorem Access.path {b : Block} (h : Access c b s)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) : Path c s (events b s) (run b s) :=
  replay b s pc h.image h.grants

theorem length (b : Block) (s : State) : (events b s).length ≤ 8 := by
  cases b <;> exact of_decide_eq_true rfl

theorem test_trace (h : At l v u ys i s) (k : At l v w ys i t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (a : s.mem.canRead (Control.place s + 1016#64) 8 = true)
    (b : t.mem.canRead (Control.place t + 1016#64) 8 = true)
    (eq : (run .test s).pc = (run .test t).pc) :
    events .test s = events .test t := by
  rw [readEvents s a,readEvents t b,eq,pc,sp,Control.place,Control.place,h.work,k.work]

theorem advance_trace (_h : At l v u ys i s) (_k : At l v w ys i t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    events .advance s = events .advance t := by
  simp (config := {decide := true}) [events,code,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,State.writeReg,State.writeReg64,State.advancePC,State.setPC,pc,sp]

#print axioms readEvents
#print axioms Access.path
#print axioms length
#print axioms test_trace
#print axioms advance_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
