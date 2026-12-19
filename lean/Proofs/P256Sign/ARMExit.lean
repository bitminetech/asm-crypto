import Proofs.P256Sign.Exit
import Proofs.P256Sign.ARMReduction

namespace Crypto.P256.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs compareModulus compare_effect)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.P256.PublicKey (orderWords)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 20000
set_option maxHeartbeats 4400000

def exhaustion : List Instr :=
  [.moveWide .W64 .MOVZ .x0 22 0, .cbz .W64 false .x23 0x7c#64]

def fetchWords (off : BitVec 12) : List Instr :=
  [addImm .x15 .sp off,.ldp .W64 false .x9 .x10 (.Offset .x15 0),
   .ldp .W64 false .x11 .x12 (.Offset .x15 16)]

def recovery := fetchWords 128 ++ reduction

theorem exit_bytes (os) :
    span os 318 2 = exhaustion ∧ span os 320 13 = recovery ∧ span os 339 3 = fetchWords 160 ∧
    span os 227 3 = fetchWords 712 ∧ span os 292 3 = fetchWords 808 := by
  cases os <;> decide +kernel

theorem exhaustion_effect (s : State) (full : Bool) (flag : s.readReg64 .x23 = bit64 full) :
    runDecoded exhaustion s =
      (s.writeReg64 .x0 22).setPC (s.pc + if full then 8#64 else 0x80#64) := by
  change s.regs.regs 23#5 = bit64 full at flag
  cases full <;> simp (config := {decide := true}) [exhaustion,runDecoded,execInstWithSvc,
    execMoveWide,State.advancePC,State.setPC,State.readReg,State.readReg64,State.writeReg64,
    State.writeReg,RegFile.read,RegFile.write,flag,bit64,BitVec.add_assoc]

theorem fetch_effect (s : State) (off : BitVec 12) (r : Reads s.mem (s.sp + off.setWidth 64)) :
    let t := runDecoded (fetchWords off) s
    limbs t = readLimbs s.mem (s.sp + off.setWidth 64) ∧ Kept 12 s t := by
  have a := r 0
  have b := r 1
  have c := r 2
  have d := r 3
  simp [BitVec.add_assoc] at a b c d
  simp (config := {decide := true}) [fetchWords,addImm,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,execLdp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,
    evalAddrMode,Memory.readSized,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,a,b,c,d]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try rfl
  all_goals try simp (config := {decide := true}) [limbs,readLimbs,State.readReg64,RegFile.read,BitVec.add_assoc]
  intro i lo hi
  have h9 : i ≠ 9#5 := by bv_omega
  have h10 : i ≠ 10#5 := by bv_omega
  have h11 : i ≠ 11#5 := by bv_omega
  have h12 : i ≠ 12#5 := by bv_omega
  have h15 : i ≠ 15#5 := by bv_omega
  simp [h9,h10,h11,h12,h15]

structure Recovery (s t : State) : Prop where
  pc : t.pc = s.pc + 52#64
  words : limbs t = reduceOrder (readLimbs s.mem (s.sp + 128#64))
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

attribute [local irreducible] runDecoded

theorem recovery_effect (s : State) (h : Ready s) (r : Reads s.mem (s.sp + 128#64)) :
    Recovery s (runDecoded recovery s) := by
  let a := runDecoded (fetchWords 128) s
  have first : limbs a = readLimbs s.mem (s.sp + 128#64) ∧ Kept 12 s a := fetch_effect s 128 r
  have p : loadAt a = loadAt s := first.2.saved 26#5 (by decide) (by decide)
  have ready : Ready a := ⟨first.2.live.trans h.live, by rw [first.2.memory,p]; exact h.readable,
    by rw [first.2.memory,p]; exact h.table⟩
  obtain ⟨words,k⟩ := reduction_effect a ready
  rw [recovery,run_append]
  refine ⟨?_,words.trans (congrArg reduceOrder first.1),k.memory.trans first.2.memory,
    k.stack.trans first.2.stack,k.live.trans first.2.live,?_⟩
  · rw [k.pc,first.2.pc,BitVec.add_assoc]; rfl
  · intro i lo hi
    exact (k.saved i lo hi).trans (first.2.saved i lo hi)

end Crypto.P256.Sign.ARM64
