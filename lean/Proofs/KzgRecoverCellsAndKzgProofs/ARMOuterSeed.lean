import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterLoop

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


def place (s : State) := s.readReg64 .x22 + 1582072#64

theorem seed (s : State) (grant : s.mem.canWrite (place s) 8 = true) :
    let t := run .seed s
    main t = main s ∧ t.status = s.status ∧
    t.mem = s.mem.write64 (place s) (s.readReg64 .x15) ∧
    t.readReg64 .x28 = s.readReg64 .x22 + 1576960#64 ∧
    t.readReg64 .x11 = s.pc + 5428#64 ∧ t.readReg64 .x12 = s.readReg64 .x22 + 1576960#64 ∧
    t.pc = s.pc + 24#64 := by
  simp [place,State.readReg64,RegFile.read] at grant
  simp (config := {decide := true}) [main,bank,run,runDecoded,code,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,place,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,execStr,State.setMem,
    Memory.writeSized,BitVec.add_assoc,grant]

theorem seed_trace (s t : State) (grant : s.mem.canWrite (place s) 8 = true)
    (other : t.mem.canWrite (place t) 8 = true) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (wk : s.readReg64 .x22 = t.readReg64 .x22) : events .seed s = events .seed t := by
  simp [place,State.readReg64,RegFile.read] at grant other wk
  rw [wk] at grant
  simp (config := {decide := true}) [events,decodedEvents,instructionObservation,dataAccesses,code,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,execStr,State.setMem,
    Memory.writeSized,BitVec.add_assoc,wk,pc,sp,grant,other]

#print axioms seed
#print axioms seed_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
