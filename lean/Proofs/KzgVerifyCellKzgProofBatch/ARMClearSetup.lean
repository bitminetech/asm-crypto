import Proofs.KzgVerifyCellKzgProofBatch.ARMClearIter

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}

def setup (s : State) := runDecoded (code .setup) s

structure Read (s : State) : Prop where
  align : s.spAligned = true
  count : s.mem.canRead (s.sp + 88#64) 8 = true
  dest : s.mem.canRead (s.sp + 48#64) 8 = true

theorem setup_effect (s : State) (r : Read s) :
    Arrays.Keep s (setup s) ∧ (setup s).mem = s.mem ∧
    ptr (setup s) = Combination.word s 48 ∧ left (setup s) = Combination.word s 88 <<< 5 ∧
    (setup s).pc = if Combination.word s 88 <<< 5 = 0#64
      then s.pc + 28#64 else s.pc + 16#64 := by
  obtain ⟨align,count,dest⟩ := r
  simp [State.spAligned] at align
  have scale (x : Address) : evalBitfield .W64 .UBFM 0#64 x 59 58 = x <<< 5 := rfl
  by_cases endAt : s.mem.read64 (s.sp + 88#64) <<< 5 = 0#64
  all_goals simp (config := {decide := true}) [setup,code,runDecoded,execInstWithSvc,execLdr,execBitfield,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,State.setPC,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,RegFile.write,RegFile.read,State.spAligned,align,count,dest,
    Arrays.Keep,ptr,left,Combination.word,BitVec.add_assoc,scale,endAt]

#print axioms setup_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
