import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerEntry
import Proofs.KzgVerifyCellKzgProofBatch.PowerSeed
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedCopy

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Kzg.FrInverse.ARM64 (copyAt)

def literal (base : Address) := base + 8096#64
def selectOps : List Instr := [.ldr .W64 .X64 false .x27 (.Offset .sp 40),
  .adr false .x11 7356,.addSubImm .W64 .ADD .x11 .x11 40 false,
  .addSubImm .W64 .ADD .x12 .x27 0 false]
def reset : List Instr := [.moveWide .W64 .MOVZ .x28 1 0]

theorem composition : code .seed = selectOps ++ (copyAt 0 ++ copyAt 16) ++ reset := rfl

theorem selected (s : State) (base : Address) (pc : s.pc = base + 696#64)
    (align : s.spAligned = true) (grant : s.mem.canRead (s.sp + 40#64) 8 = true) :
    let t := runDecoded selectOps s
    t.readReg64 .x11 = literal base ∧ t.readReg64 .x12 = s.mem.read64 (s.sp + 40#64) ∧
    t.readReg64 .x27 = s.mem.read64 (s.sp + 40#64) ∧
    t.pc = base + 712#64 ∧ t.mem = s.mem ∧ Arrays.Keep s t := by
  simp [State.spAligned] at align
  simp (config := {decide := true}) [selectOps,Arrays.Keep,State.spAligned,align,grant,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.readSized,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    addWithCarry64_add,State.advancePC,State.readReg64,State.writeReg64,State.readReg,State.writeReg,
    RegFile.read,RegFile.write,literal,pc,BitVec.add_assoc]

theorem reset_effect (s : State) :
    runDecoded reset s = (s.writeReg64 .x28 1#64).advancePC := by
  simp (config := {decide := true}) [reset,runDecoded,execInstWithSvc,execMoveWide,State.advancePC,
    State.writeReg,State.writeReg64]

#print axioms composition
#print axioms selected
#print axioms reset_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
