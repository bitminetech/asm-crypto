import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketPoints

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)


def ops : List Instr :=
  [.addSubImm .W64 .ADD .x28 .x23 128 true,
    .addSubImm .W64 .ADD .x28 .x28 640 false,.moveWide .W64 .MOVZ .x9 2 0,
    .str .X64 .x9 (.Offset .x28 0)]

def cpu (s : State) := runDecoded ops s
def log (s : State) : Events := decodedEvents ops s

theorem linked {q : Placement} (profile : q ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program q) 1104 ops = true := by
  have all : (arm64ShaCalls).all (fun k => checkStraightLine (Calls.program k) 1104 ops) = true := by
    decide +kernel
  exact List.all_eq_true.mp all _ profile


theorem effect (s : State) (write : s.mem.canWrite (s.readReg64 .x23 + 524928#64) 8 = true) :
    let t := cpu s
    t.pc = s.pc + 16#64 ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x28 = s.readReg64 .x23 + 524928#64 ∧ t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.mem = s.mem.write64 (s.readReg64 .x23 + 524928#64) 2#64 := by
  unfold cpu
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at write
  simp (config := {decide := true}) [runDecoded,ops,execInstWithSvc,execStr,
    execAddSubImm,execMoveWide,evalAddSub,addWithCarry64_add,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,
    RegFile.read,RegFile.write,State.advancePC,write,BitVec.add_assoc]

#print axioms linked
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
