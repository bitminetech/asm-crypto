import Proofs.KzgEvaluate.ARMSkip
namespace Crypto.Kzg.Evaluate.ARM64

open Crypto.Kzg.BatchInverse (Stored residue stored_transfer)
open Crypto.BlsG1Neg (copiedMemory)
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000


open Arm64
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.Kzg.FrInverse.ARM64 (copyPair copiedPair pair_registers pair_effect four_effect copy_two_words)

def polyAddr (s : State) := s.readReg64 .x20 + (s.readReg64 .x25 <<< 5)
def hitLocate : List Instr := [.addSubShift .W64 .ADD .x9 .x20 .x25 .LSL 5,
  .addSubImm .W64 .ADD .x11 .x9 0 false,.addSubImm .W64 .ADD .x12 .x19 0 false]

theorem hit_pairs : hitCopy = hitLocate ++ (copyPair ++ copyPair) := by decide +kernel

def hitLocated (s : State) :=
  (((s.writeReg64 .x9 (polyAddr s)).writeReg64 .x11 (polyAddr s)).writeReg64 .x12 (s.readReg64 .x19)).setPC (s.pc + 12#64)

theorem hit_locate_effect (s : State) : runDecoded hitLocate s = hitLocated s := by
  simp (config := {decide := true}) [hitLocate,hitLocated,polyAddr,runDecoded,execInstWithSvc,
    execAddSubImm,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,RegFile.read,
    RegFile.write,BitVec.add_assoc]

structure HitCopied (s t : State) : Prop where
  pc : t.pc = s.pc + 28#64
  live : t.status = s.status
  stack : t.sp = s.sp
  stable : ∀ i : BitVec 5, 19 ≤ i.toNat → t.regs.regs i = s.regs.regs i
  memory : t.mem = writeLimbs s.mem (s.readReg64 .x19) (readLimbs s.mem (polyAddr s))

theorem hit_effect (s : State)
    (input : Region.Valid ⟨polyAddr s,32⟩)
    (output : Region.Valid ⟨s.readReg64 .x19,32⟩)
    (apart : Region.Disjoint ⟨polyAddr s,32⟩ ⟨s.readReg64 .x19,32⟩)
    (r : ReadBlock s.mem (polyAddr s)) (w : WriteBlock s.mem (s.readReg64 .x19)) :
    HitCopied s (runDecoded hitCopy s) := by
  rw [hit_pairs,run_append,hit_locate_effect]
  obtain ⟨mem,sp,pc,live,_⟩ := four_effect (hitLocated s) input output apart r w
  refine ⟨pc.trans ?_,live,sp,?_,mem⟩
  · change s.pc + 12#64 + 16#64 = _
    rw [BitVec.add_assoc]
    rfl
  · intro i hi
    rw [preserve (hitLocated s) r w i hi]
    have a : i ≠ 11#5 := by rintro rfl; contradiction
    have b : i ≠ 12#5 := by rintro rfl; contradiction
    have d : i ≠ 9#5 := by rintro rfl; contradiction
    simp [d,hitLocated,State.writeReg64,State.setPC,RegFile.write,a,b]

open Crypto.Kzg.BatchInverse.ARM64 (blockEvents)
open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)




open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Kzg.FrInverse.ARM64 (copyTwo copy_two_words)
theorem hit_events (s : State) (r : ReadBlock s.mem (polyAddr s)) (w : WriteBlock s.mem (s.readReg64 .x19)) :
    decodedEvents hitCopy s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[]⟩,⟨s.pc+8#64,s.pc+12#64,s.sp,s.sp,[]⟩] ++
      blockEvents (s.pc+12#64) s.sp (polyAddr s) (s.readReg64 .x19) true := by
  have c' : (copyTwo s.mem (polyAddr s) (s.readReg64 .x19)).canRead ((polyAddr s)+16#64) 8 = true := by
    rw [copy_two_words,Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r.third]
  have d' : (copyTwo s.mem (polyAddr s) (s.readReg64 .x19)).canRead ((polyAddr s)+24#64) 8 = true := by
    rw [copy_two_words,Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r.fourth]
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨e,f,g,h⟩ := w
  rw [hitCopy_bytes]
  simp (config := {decide := true}) [polyAddr,State.readReg64,RegFile.read,copyTwo,BitVec.add_assoc] at a b c d e f g h c' d'
  simp (config := {decide := true}) [polyAddr,hitCopyOps,execAddSubShift,shiftVal,shift64,execAddSubImm,evalAddSub,addWithCarry64_add,decodedEvents,blockEvents,instructionObservation,dataAccesses,MemWidth.bytes,runDecoded,execInstWithSvc,execLdp,
    execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,
    Memory.readSized,Memory.writeSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,State.setMem,RegFile.read,RegFile.write,
    readLimbs,writeLimbs,writeWords,wordAt,BitVec.add_assoc,a,b,c',d',e,f,g,h]


end Crypto.Kzg.Evaluate.ARM64
