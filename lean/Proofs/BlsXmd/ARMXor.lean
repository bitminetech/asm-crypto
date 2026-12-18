import Proofs.BlsXmd.ARMProgram
import Proofs.BlsXmd.Encoding

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

def firstWord (s : CPU) (off : Address) := s.mem.read64 (s.readReg64 .x22+off)
def lastWord (s : CPU) (off : Address) := s.mem.read64 (s.readReg64 .x22+(off+32))
def combined (s : CPU) (off : Address) := firstWord s off ^^^ lastWord s off

structure ReadyXor (s : CPU) (off : Address) : Prop where
  first : s.mem.canRead (s.readReg64 .x22+off) 8 = true
  last : s.mem.canRead (s.readReg64 .x22+(off+32)) 8 = true
  dest : s.mem.canWrite (s.readReg64 .x26+off) 8 = true

def mixed (s : CPU) (off : Address) : CPU :=
  let t := ((s.writeReg64 .x9 (firstWord s off)).writeReg64 .x10 (lastWord s off)).writeReg64
    .x9 (combined s off)
  (t.setMem (s.mem.write64 (s.readReg64 .x26+off) (combined s off))).setPC (s.pc+16)

theorem xor_step (s : CPU) (off : Address) (ok : ReadyXor s off) :
    runDecoded (xorAt off) s = mixed s off := by
  obtain ⟨a,b,c⟩ := ok
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at a b c
  simp (config := {decide := true}) [xorAt,read64,store64,runDecoded,mixed,combined,firstWord,lastWord,
    execInstWithSvc,execLdr,execStr,execLogicalShift,evalLogical,shiftVal,shift64,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Arm64.State.readReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,RegFile.write,Arm64.State.setPC,
    Arm64.State.advancePC,Arm64.State.setMem,Memory.readSized,Memory.writeSized,BitVec.add_assoc,a,b,c]

def xorEvents (pc sp left right out : Address) : List InstructionObservation :=
  [⟨pc,pc+4,sp,sp,[⟨false,left,8⟩]⟩,⟨pc+4,pc+8,sp,sp,[⟨false,right,8⟩]⟩,
   ⟨pc+8,pc+12,sp,sp,[]⟩,⟨pc+12,pc+16,sp,sp,[⟨true,out,8⟩]⟩]

theorem xor_events (s : CPU) (off : Address) (ok : ReadyXor s off) :
    decodedEvents (xorAt off) s = xorEvents s.pc s.sp (s.readReg64 .x22+off)
      (s.readReg64 .x22+(off+32)) (s.readReg64 .x26+off) := by
  obtain ⟨a,b,c⟩ := ok
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at a b c
  simp (config := {decide := true}) [xorAt,read64,store64,decodedEvents,xorEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execLdr,execStr,execLogicalShift,
    evalLogical,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,Arm64.State.setMem,
    MemWidth.bytes,BitVec.add_assoc,a,b,c]

def Holds (m : Memory) (base : Address) (bytes : ByteArray) : Prop :=
  ∀ i : Fin bytes.size, m.read8 (addr base i.val) = bytes[i.val].toBitVec

theorem Holds.word {m : Memory} {base : Address} {bytes : ByteArray} (h : Holds m base bytes)
    (i : Nat) (fits : i+8 ≤ bytes.size) : WordAt bytes i (m.read64 (addr base i)) := by
  intro j hj
  have ok : i+j < bytes.size := by omega
  refine ⟨ok,?_⟩
  rw [read64_byte m (addr base i) ⟨j,hj⟩]
  change m.read8 (addr base i + BitVec.ofNat 64 j) = _
  rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact h ⟨_,ok⟩

def mixedWord (s : CPU) (i : Nat) := combined s (BitVec.ofNat 64 (8*i))

theorem mixed_bytes (s : CPU) (a b : ByteArray) (sa : a.size = 32) (sb : b.size = 32)
    (left : Holds s.mem (s.readReg64 .x22) a)
    (right : Holds s.mem (s.readReg64 .x22+32#64) b) :
    Holds (writeWords s.mem (s.readReg64 .x26) (mixedWord s) 4) (s.readReg64 .x26)
      (EthLib.Cryptography.Bls.HashToCurve.strxor a b) := by
  intro i
  have hi : i.val < 32 := Nat.lt_of_lt_of_le i.isLt (by rw [xor_size,sa,sb];decide)
  let j := i.val / 8
  let k : Fin 8 := ⟨i.val % 8,by omega⟩
  have atByte : 8*j + k.val = i.val := by dsimp [j,k];omega
  have small : j < 4 := by unfold j;omega
  have second : WordAt b (8*j) (lastWord s (BitVec.ofNat 64 (8*j))) := by
    unfold lastWord
    rw [BitVec.add_comm (BitVec.ofNat 64 (8*j)),← BitVec.add_assoc]
    exact right.word _ (by omega)
  have w : WordAt (EthLib.Cryptography.Bls.HashToCurve.strxor a b) (8*j) (mixedWord s j) :=
    xor_word (left.word _ (by omega)) second
  obtain ⟨_,same⟩ := w k.val k.isLt
  have output := writeWords_byte s.mem (s.readReg64 .x26) (mixedWord s) 4 j k small (by decide)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,atByte] at output
  rw [addr,output,same]
  simp only [atByte]

#print axioms xor_step
#print axioms xor_events
#print axioms Holds.word
#print axioms mixed_bytes

end Crypto.BlsXmd.ARM64
