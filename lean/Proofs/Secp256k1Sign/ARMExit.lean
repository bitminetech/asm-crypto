import Proofs.Secp256k1Sign.Exit
import Proofs.Secp256k1Sign.ARMReduction

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs compareModulus compare_effect)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.Secp256k1.PublicKey (orderWords)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 20000
set_option maxHeartbeats 4400000

def exhaustion : List Instr :=
  [.moveWide .W64 .MOVZ .x0 22 0, .cbz .W64 false .x23 0xac#64]

def fetchWords (off : BitVec 12) : List Instr :=
  [addImm .x15 .sp off,.ldp .W64 false .x9 .x10 (.Offset .x15 0),
   .ldp .W64 false .x11 .x12 (.Offset .x15 16)]

def overflow : List Instr :=
  [.moveWide .W64 .MOVZ .x0 23 0, .bCond .CS 0x80#64]

def recovery := ((fetchWords 128 ++ loadOrder) ++ compareModulus) ++ overflow

theorem exit_bytes (os) :
    span os 318 2 = exhaustion ∧ span os 320 11 = recovery ∧ span os 337 3 = fetchWords 160 ∧
    span os 227 3 = fetchWords 712 ∧ span os 292 3 = fetchWords 808 := by
  cases os <;> decide +kernel

theorem exhaustion_effect (s : State) (full : Bool) (flag : s.readReg64 .x23 = bit64 full) :
    runDecoded exhaustion s =
      (s.writeReg64 .x0 22).setPC (s.pc + if full then 8#64 else 0xb0#64) := by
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

theorem overflow_effect (s : State) :
    runDecoded overflow s =
      (s.writeReg64 .x0 23).setPC (s.pc + if s.pstate.c then 0x84#64 else 8#64) := by
  cases flag : s.pstate.c <;> simp [overflow,runDecoded,execInstWithSvc,execMoveWide,ConditionHolds,
    State.advancePC,State.setPC,State.writeReg,State.writeReg64,flag,BitVec.add_assoc]

structure Recovery (s t : State) : Prop where
  pc : t.pc = s.pc + if (readLimbs s.mem (s.sp + 128#64)).value < order then 44#64 else 168#64
  status : t.readReg64 .x0 = 23#64
  words : limbs t = readLimbs s.mem (s.sp + 128#64)
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

attribute [local irreducible] runDecoded

theorem recovery_effect (s : State) (h : Ready s) (r : Reads s.mem (s.sp + 128#64)) :
    Recovery s (runDecoded recovery s) := by
  let a := runDecoded (fetchWords 128) s
  let b := runDecoded loadOrder a
  let t := runDecoded compareModulus b
  have first : limbs a = readLimbs s.mem (s.sp + 128#64) ∧ Kept 12 s a := fetch_effect s 128 r
  have p : loadAt a = loadAt s := first.2.saved 26#5 (by decide) (by decide)
  have ready : Ready a := ⟨first.2.live.trans h.live, by rw [first.2.memory,p]; exact h.readable,
    by rw [first.2.memory,p]; exact h.table⟩
  obtain ⟨ord,word,k⟩ := load_order a ready
  have cmp : Crypto.P256.PointLoad.ARM64.Comparison b t := compare_effect b
  rw [recovery,run_append,run_append,run_append,overflow_effect]
  change Recovery s ((t.writeReg64 .x0 23).setPC (t.pc + if t.pstate.c then 132#64 else 8#64))
  refine ⟨?_,?_,?_,cmp.memory.trans (k.memory.trans first.2.memory),
    cmp.stack.trans (k.stack.trans first.2.stack),cmp.status.trans (k.live.trans first.2.live),?_⟩
  · have pc : t.pc = s.pc + 36#64 := by
      rw [cmp.pc]; unfold b; rw [k.pc,first.2.pc]; simp [BitVec.add_assoc]
    have below : t.pstate.c = false ↔ (readLimbs s.mem (s.sp + 128#64)).value < order := by
      rw [cmp.carry,Bool.not_eq_false',Crypto.Kzg.FrFromBytes.borrow_limbs]
      unfold b
      rw [word,ord,first.1,PublicKey.orderWords_value]
    change t.pc + _ = _
    simp only [pc,← below]
    cases t.pstate.c <;> simp [BitVec.add_assoc]
  · rfl
  · have x : limbs b = readLimbs s.mem (s.sp + 128#64) := word.trans first.1
    rw [← x]
    simp (config := {decide := true}) [limbs,State.writeReg64,State.readReg64,RegFile.read,
      RegFile.write,State.setPC,cmp.registers]
  · intro i lo hi
    have n : i ≠ 0#5 := by bv_omega
    have saved : b.readReg64 (.gpr i) = s.readReg64 (.gpr i) :=
      (k.saved i lo hi).trans (first.2.saved i lo hi)
    simpa [State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write,Reg.x0,
      n,cmp.registers] using saved

end Crypto.Secp256k1.Sign.ARM64
