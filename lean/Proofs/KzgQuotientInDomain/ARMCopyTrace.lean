import Proofs.KzgBatchInverse.ARMCopyTrace
import Proofs.KzgQuotientInDomain.ARMFill

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.BatchInverse.ARM64 (blockEvents)
open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)




open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Kzg.FrInverse.ARM64 (copyTwo copy_two_words)
theorem copy_events (s : State) (r : ReadBlock s.mem (s.sp + 32#64)) (w : WriteBlock s.mem (s.readReg64 .x19)) :
    decodedEvents copy s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[]⟩] ++
      blockEvents (s.pc+8#64) s.sp (s.sp+32#64) (s.readReg64 .x19) true := by
  have c' : (copyTwo s.mem (s.sp+32#64) (s.readReg64 .x19)).canRead ((s.sp+32#64)+16#64) 8 = true := by
    rw [copy_two_words,Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r.third]
  have d' : (copyTwo s.mem (s.sp+32#64) (s.readReg64 .x19)).canRead ((s.sp+32#64)+24#64) 8 = true := by
    rw [copy_two_words,Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r.fourth]
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨e,f,g,h⟩ := w
  rw [copy_bytes]
  simp (config := {decide := true}) [State.readReg64,RegFile.read,copyTwo,BitVec.add_assoc] at a b c d e f g h c' d'
  simp (config := {decide := true}) [copyOps,execAddSubImm,evalAddSub,addWithCarry64_add,decodedEvents,blockEvents,instructionObservation,dataAccesses,MemWidth.bytes,runDecoded,execInstWithSvc,execLdp,
    execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,
    Memory.readSized,Memory.writeSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,State.setMem,RegFile.read,RegFile.write,
    readLimbs,writeLimbs,writeWords,wordAt,BitVec.add_assoc,a,b,c',d',e,f,g,h]


end Crypto.Kzg.QuotientInDomain.ARM64
