import Proofs.BlsFpFromBytes64.ARMCode
import Proofs.BlsFpFromBytes64.Encoding

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)

def loadSource (s : State) (source : Nat) : Word :=
  s.readReg64 .x20 + BitVec.ofNat 64 source

def loadTarget (s : State) (destination : Nat) : Word :=
  s.sp + BitVec.ofNat 64 destination

def decodedPair (s : State) (source destination : Nat) : State :=
  let src := loadSource s source
  let dst := loadTarget s destination
  let low := rev64 (s.mem.read64 (src + 8#64))
  let high := rev64 (s.mem.read64 src)
  let m := (s.mem.write64 dst low).write64 (dst + 8#64) high
  ((((s.writeReg64 .x9 low).writeReg64 .x10 high).setMem m).setPC (s.pc + 16#64))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
theorem load_pair_effect (s : State) (source destination : Nat)
    (aligned : s.spAligned = true)
    (readLow : s.mem.canRead (loadSource s source) 8 = true)
    (readHigh : s.mem.canRead (loadSource s source + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (loadTarget s destination) 8 = true)
    (writeHigh : s.mem.canWrite (loadTarget s destination + 8#64) 8 = true) :
    runDecoded (loadPair source destination) s = decodedPair s source destination := by
  simp (config := {decide := true}) [loadSource, loadTarget, State.readReg64, RegFile.read,
    BitVec.add_assoc] at readLow readHigh writeLow writeHigh
  simp only [State.spAligned] at aligned
  simp (config := {decide := true}) [loadPair, loadSource, loadTarget, decodedPair, runDecoded,
    execInstWithSvc, execLdp, execStp, execDataProc1, evalAddrMode,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setMem, State.spAligned,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, Reg.x9, Reg.x10, Reg.x20,
    BitVec.add_assoc, aligned, readLow, readHigh, writeLow, writeHigh]
  all_goals congr 2
  all_goals funext i
  all_goals by_cases first : i = 9#5 <;> by_cases second : i = 10#5 <;> simp [first, second]

theorem decoded_pair_memory (s : State) (source destination : Nat) :
    (decodedPair s source destination).mem =
      (s.mem.write64 (loadTarget s destination) (decodeWord s.mem (loadSource s source + 8#64))).write64
      (loadTarget s destination + 8#64) (decodeWord s.mem (loadSource s source)) := by
  simp [decodedPair, reverse_load_word]

end Crypto.BlsFpFromBytes64.ARM64
