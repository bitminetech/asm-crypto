import Proofs.KzgRecoverCellsAndKzgProofs.ARMBank
import Proofs.KzgRecoverCellsAndKzgProofs.ARMFront

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (code)
open Crypto.Kzg.BatchImages.ARM64

def beginChecks (s : State) := runDecoded (code .advance) s
def loadCount (s : State) := s.mem.read64 (s.readReg64 .x20 + 16)

theorem advance (s : State) (read : s.mem.canRead (s.readReg64 .x20 + 16) 8 = true) :
    let t := beginChecks s
    t.pc = s.pc + 8#64 ∧
    bank t = {bank s with work := (bank s).work + 8} ∧
    t.readReg64 .x25 = loadCount s ∧ t.mem = s.mem ∧ t.status = s.status := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at read
  simp (config := {decide := true}) [beginChecks,code,bank,loadCount,runDecoded,execInstWithSvc,execLdr,
    execAddSubImm,evalAddSub,addWithCarry64_add,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,read,BitVec.add_assoc]

#print axioms advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
