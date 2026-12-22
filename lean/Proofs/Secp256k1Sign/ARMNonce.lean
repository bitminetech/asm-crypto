import Proofs.Secp256k1Sign.ARMGate

namespace Crypto.Secp256k1.Sign.ARM64

open Arm64
open ECDH.ARM64 (run_append)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Secp256k1.PublicKey (valid orderWords)
open Crypto.BlsSecretKey.ARM64 (Reads)

set_option maxRecDepth 15000
set_option maxHeartbeats 4600000

def mark : Instr := .condCompareImm .W64 true .x13 0 4 .CC

def mask : List Instr :=
  [.condSelect .W64 .CSINC .x22 .xzr .xzr .EQ,
   .condSelect .W64 .CSINC .x9 .x9 .xzr .NE,
   .condSelect .W64 .CSEL .x10 .x10 .xzr .NE,
   .condSelect .W64 .CSEL .x11 .x11 .xzr .NE,
   .condSelect .W64 .CSEL .x12 .x12 .xzr .NE]

def nonce := (check ++ [mark]) ++ mask

theorem nonce_bytes (os) : span os 201 15 = nonce := by cases os <;> decide +kernel

structure Marked (s t : State) : Prop where
  zero : t.pstate.z = true ↔ (if s.pstate.c then 0#64 else s.readReg64 .x13) = 0#64
  regs : t.regs = s.regs
  pc : t.pc = s.pc + 4#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

theorem mark_effect (s : State) : Marked s (runDecoded [mark] s) := by
  cases c : s.pstate.c <;> constructor <;>
    simp (config := {decide := true}) [mark, runDecoded, execInstWithSvc, execCondCompare,
      ConditionHolds, c, evalAddSub, AddWithCarry64, State.advancePC, State.setPState,
      State.setPC, PState.ofBits4, State.readReg, State.readReg64]
  bv_kernel

structure Masked (s t : State) : Prop where
  words : limbs t = if s.pstate.z then ⟨1,0,0,0⟩ else limbs s
  flag : t.readReg64 .x22 = if s.pstate.z then 0 else 1
  pc : t.pc = s.pc + 20#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → i ≠ 22#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem mask_effect (s : State) : Masked s (runDecoded mask s) := by
  cases z : s.pstate.z <;> constructor
  all_goals
    try
      intro i low high h22
      have h9 : i ≠ 9#5 := by intro e; subst i; contradiction
      have h10 : i ≠ 10#5 := by intro e; subst i; contradiction
      have h11 : i ≠ 11#5 := by intro e; subst i; contradiction
      have h12 : i ≠ 12#5 := by intro e; subst i; contradiction
      simp [mask, runDecoded, execInstWithSvc, execCondSelect, ConditionHolds, z,
        State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64, State.writeReg,
        RegFile.read, RegFile.write, Reg.x22, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
        Ne.symm h22, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, h22, h9, h10, h11, h12]
  all_goals
    simp (config := {decide := true}) [mask, runDecoded, execInstWithSvc, execCondSelect, ConditionHolds, z,
      State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64, State.writeReg,
      RegFile.read, RegFile.write, limbs, Reg.xzr, BitVec.add_assoc]

structure Selected (s t : State) : Prop where
  words : limbs t = safeWords (limbs s)
  flag : t.readReg64 .x22 = if valid (limbs s).value then 1 else 0
  pc : t.pc = s.pc + 60#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → i ≠ 22#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

attribute [local irreducible] runDecoded

theorem nonce_effect (s : State) (readable : Reads s.mem (loadAt s))
    (table : readLimbs s.mem (loadAt s) = orderWords) :
    Selected s (runDecoded nonce s) := by
  let a := runDecoded check s
  let b := runDecoded [mark] a
  have first : Checked s a := check_effect s readable table
  have mid : Marked a b := mark_effect a
  have last := mask_effect b
  have zero : b.pstate.z = true ↔ valid (limbs s).value = false := mid.zero.trans first.zero
  have same : limbs b = limbs a := by simp only [limbs, State.readReg64, mid.regs]
  rw [nonce, run_append, run_append]
  change Selected s (runDecoded mask b)
  constructor
  · simp only [last.words, zero, same, first.scalar, safeWords]
    cases valid (limbs s).value <;> rfl
  · simp only [last.flag, zero]
    cases valid (limbs s).value <;> rfl
  · rw [last.pc, mid.pc, first.pc]; simp [BitVec.add_assoc]
  · exact last.stack.trans (mid.stack.trans first.stack)
  · exact last.memory.trans (mid.memory.trans first.memory)
  · exact last.live.trans (mid.live.trans first.live)
  · intro i low high away
    rw [last.saved i low high away, ← first.saved i low high]
    simp only [State.readReg64, mid.regs]

end Crypto.Secp256k1.Sign.ARM64
