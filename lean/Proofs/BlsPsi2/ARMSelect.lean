import Proofs.BlsPsi2.ARMCode
import Proofs.BlsPsi2.Select
import Proofs.ARM64.ImportedMemory

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsPsi2 (finiteMask selectWord select_word)

def bitwise (op : LogicalOp) (d a b : Reg) : Instr := .logicalShift .W64 op d a b .LSL 0

def selectWords : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x13 0),
   .ldp .W64 false .x11 .x12 (.PostIndex .x14 16),
   bitwise .EOR .x11 .x9 .x11, bitwise .EOR .x12 .x10 .x12,
   bitwise .AND .x11 .x11 .x20, bitwise .AND .x12 .x12 .x20,
   bitwise .EOR .x9 .x9 .x11, bitwise .EOR .x10 .x10 .x12,
   .stp .W64 .x9 .x10 (.PostIndex .x13 16)]

def decrement : Instr := .addSubImm .W64 .SUBS .x15 .x15 1 false
def loopBack : Instr := .bCond .NE (-40#64)
def selection : List Instr := selectWords ++ [decrement,loopBack]

theorem selection_sites : (code.drop 41).take 11 = selection ∧ (code.drop 58).take 11 = selection := by
  decide +kernel

structure SelectPermits (s : State) : Prop where
  old0 : s.mem.canRead (s.readReg64 .x13) 8 = true
  old1 : s.mem.canRead (s.readReg64 .x13+8#64) 8 = true
  new0 : s.mem.canRead (s.readReg64 .x14) 8 = true
  new1 : s.mem.canRead (s.readReg64 .x14+8#64) 8 = true
  write0 : s.mem.canWrite (s.readReg64 .x13) 8 = true
  write1 : s.mem.canWrite (s.readReg64 .x13+8#64) 8 = true

def lowWord (s : State) : BitVec 64 :=
  selectWord (s.mem.read64 (s.readReg64 .x13)) (s.mem.read64 (s.readReg64 .x14)) (s.readReg64 .x20)

def highWord (s : State) : BitVec 64 :=
  selectWord (s.mem.read64 (s.readReg64 .x13+8#64)) (s.mem.read64 (s.readReg64 .x14+8#64)) (s.readReg64 .x20)

def selectedWords (s : State) : State :=
  let old := s.readReg64 .x13
  let new := s.readReg64 .x14
  let old0 := s.mem.read64 old
  let old1 := s.mem.read64 (old+8#64)
  let new0 := s.mem.read64 new
  let new1 := s.mem.read64 (new+8#64)
  let mask := s.readReg64 .x20
  (s.writeReg64 .x13 (old+16#64)).writeReg64 .x14 (new+16#64)
    |>.writeReg64 .x9 (lowWord s)
    |>.writeReg64 .x10 (highWord s)
    |>.writeReg64 .x11 ((old0 ^^^ new0) &&& mask)
    |>.writeReg64 .x12 ((old1 ^^^ new1) &&& mask)
    |>.setMem ((s.mem.write64 old (lowWord s)).write64 (old+8#64) (highWord s))
    |>.setPC (s.pc+36#64)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem select_words (s : State) (rights : SelectPermits s) :
    runDecoded selectWords s = selectedWords s := by
  rcases rights with ⟨r0,r1,r2,r3,w0,w1⟩
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at r0 r1 r2 r3 w0 w1
  simp (config := {decide := true}) [selectWords,selectedWords,lowWord,highWord,selectWord,bitwise,
    runDecoded,execInstWithSvc,execLdp,execStp,execLogicalShift,evalLogical,shiftVal,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.setMem,Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,
    r0,r1,r2,r3,w0,w1,BitVec.add_assoc,BitVec.xor_comm]
  funext index
  by_cases h9 : index = 9#5 <;> by_cases h10 : index = 10#5 <;>
    by_cases h11 : index = 11#5 <;> by_cases h12 : index = 12#5 <;>
    by_cases h13 : index = 13#5 <;> by_cases h14 : index = 14#5 <;> simp [*]

theorem low_finite {s : State} {finite : Bool} (mask : s.readReg64 .x20 = finiteMask finite) :
    lowWord s = if finite then s.mem.read64 (s.readReg64 .x14) else s.mem.read64 (s.readReg64 .x13) := by
  rw [lowWord,mask,select_word]

theorem high_finite {s : State} {finite : Bool} (mask : s.readReg64 .x20 = finiteMask finite) :
    highWord s = if finite then s.mem.read64 (s.readReg64 .x14+8#64) else s.mem.read64 (s.readReg64 .x13+8#64) := by
  rw [highWord,mask,select_word]

end Crypto.BlsPsi2.ARM64
