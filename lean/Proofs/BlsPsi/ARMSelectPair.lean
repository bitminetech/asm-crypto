import Proofs.BlsPsi.ARMFragments

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsPsi2 (selectWord select_word)
open Crypto.BlsPsi2.ARM64 (bitwise)

structure SelectPermits (s : State) : Prop where
  old0 : s.mem.canRead (s.readReg64 .x13) 8 = true
  old1 : s.mem.canRead (s.readReg64 .x13+8#64) 8 = true
  new0 : s.mem.canRead (s.readReg64 .x14) 8 = true
  new1 : s.mem.canRead (s.readReg64 .x14+8#64) 8 = true
  write0 : s.mem.canWrite (s.readReg64 .x16) 8 = true
  write1 : s.mem.canWrite (s.readReg64 .x16+8#64) 8 = true

def lowWord (s : State) : BitVec 64 :=
  selectWord (s.mem.read64 (s.readReg64 .x13)) (s.mem.read64 (s.readReg64 .x14)) (s.readReg64 .x22)

def highWord (s : State) : BitVec 64 :=
  selectWord (s.mem.read64 (s.readReg64 .x13+8#64)) (s.mem.read64 (s.readReg64 .x14+8#64)) (s.readReg64 .x22)

def selectedWords (s : State) : State :=
  let old := s.readReg64 .x13
  let new := s.readReg64 .x14
  let dst := s.readReg64 .x16
  let old0 := s.mem.read64 old
  let old1 := s.mem.read64 (old+8#64)
  let new0 := s.mem.read64 new
  let new1 := s.mem.read64 (new+8#64)
  let mask := s.readReg64 .x22
  (s.writeReg64 .x13 (old+16#64)).writeReg64 .x14 (new+16#64)
    |>.writeReg64 .x16 (dst+16#64)
    |>.writeReg64 .x9 (lowWord s)
    |>.writeReg64 .x10 (highWord s)
    |>.writeReg64 .x11 ((old0 ^^^ new0) &&& mask)
    |>.writeReg64 .x12 ((old1 ^^^ new1) &&& mask)
    |>.setMem ((s.mem.write64 dst (lowWord s)).write64 (dst+8#64) (highWord s))
    |>.setPC (s.pc+36#64)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem select_pair (s : State) (rights : SelectPermits s) :
    runDecoded selectPair s = selectedWords s := by
  rcases rights with ⟨r0,r1,r2,r3,w0,w1⟩
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at r0 r1 r2 r3 w0 w1
  simp (config := {decide := true}) [selectPair,selectedWords,lowWord,highWord,selectWord,bitwise,
    runDecoded,execInstWithSvc,execLdp,execStp,execLogicalShift,evalLogical,shiftVal,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.setMem,Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,
    r0,r1,r2,r3,w0,w1,BitVec.add_assoc,BitVec.xor_comm]
  funext index
  by_cases h9 : index = 9#5 <;> by_cases h10 : index = 10#5 <;>
    by_cases h11 : index = 11#5 <;> by_cases h12 : index = 12#5 <;>
    by_cases h13 : index = 13#5 <;> by_cases h14 : index = 14#5 <;> by_cases h16 : index = 16#5 <;> simp [*]

theorem low_finite {s : State} {finite : Bool} (mask : s.readReg64 .x22 = Crypto.BlsPsi2.finiteMask finite) :
    lowWord s = if finite then s.mem.read64 (s.readReg64 .x14) else s.mem.read64 (s.readReg64 .x13) := by
  rw [lowWord,mask,select_word]

theorem high_finite {s : State} {finite : Bool} (mask : s.readReg64 .x22 = Crypto.BlsPsi2.finiteMask finite) :
    highWord s = if finite then s.mem.read64 (s.readReg64 .x14+8#64) else s.mem.read64 (s.readReg64 .x13+8#64) := by
  rw [highWord,mask,select_word]

end Crypto.BlsPsi.ARM64
