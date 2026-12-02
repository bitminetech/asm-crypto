import Proofs.AES128CTR.ARM64Code
import Proofs.AES128CTR.Counter
import Proofs.Poly1305.ARM64Replay
import Proofs.Poly1305.ARM64Emit
import Proofs.ChaCha20.KernelBV

namespace Crypto.AES128CTR.ARM64

open Crypto.Reference (CTRIncrement)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage Replay fragment_replay addWithCarry64_word word_add_result)

def counterRegisters (s : Arm64.State) : CounterWords :=
  ⟨s.readReg64 .x24, s.readReg64 .x25⟩

def incrementOffset : CTRIncrement → Nat
  | .full => 0x5c
  | .low32 => 0x68

def incrementCode : CTRIncrement → List Arm64.Instr
  | .full => [.addSubImm .W64 .ADDS .x25 .x25 1 false,
      .addSubCarry .W64 .ADD .x24 .x24 .xzr]
  | .low32 => [.addSubImm .W32 .ADD .x10 .x25 1 false,
      .bitfield .W64 .BFM .x25 .x10 0 31]

set_option maxRecDepth 8192 in
theorem increment_bound (mode : CTRIncrement) :
    checkStraightLine (routineImage ctrXorInstructions) (incrementOffset mode) (incrementCode mode) = true := by
  cases mode <;> decide +kernel

private theorem addOneCarry (a : BitVec 64) :
    BitVec.ofNat 64 (addWord a 1#64 false).2.toNat = (if a + 1#64 = 0#64 then 1#64 else 0#64) := by
  change BitVec.ofNat 64 (decide (2 ^ 64 ≤ a.toNat + 1)).toNat = _
  by_cases zero : a + 1#64 = 0#64
  · rw [if_pos zero, show decide (2 ^ 64 ≤ a.toNat + 1) = true from decide_eq_true ((counterCarry a).mp zero)]
    rfl
  · have small : ¬ 2 ^ 64 ≤ a.toNat + 1 := fun large => zero ((counterCarry a).mpr large)
    rw [if_neg zero, show decide (2 ^ 64 ≤ a.toNat + 1) = false from decide_eq_false small]
    rfl

set_option maxRecDepth 4096 in
theorem increment_full_effect (s : Arm64.State) :
    let out := runDecoded (incrementCode .full) s
    counterRegisters out = (counterRegisters s).advance .full ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 8#64 := by
  have adds (a b : BitVec 64) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : BitVec 64) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [incrementCode, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x24, Arm64.Reg.x25, counterRegisters, CounterWords.advance,
    adds, carry, word_add_result, BitVec.add_assoc]
  exact addOneCarry _

set_option maxRecDepth 4096 in
theorem increment_low32_effect (s : Arm64.State) :
    let out := runDecoded (incrementCode .low32) s
    counterRegisters out = (counterRegisters s).advance .low32 ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [incrementCode, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execBitfield, Arm64.evalAddSub, Arm64.evalBitfield, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x10, Arm64.Reg.x24, Arm64.Reg.x25, counterRegisters,
    CounterWords.advance, BitVec.add_assoc, Crypto.ARM64.Imported.addWithCarry32_add,
    Arm64.State.readReg32]
  generalize s.readReg64 (Arm64.Reg.gpr 25#5) = low
  change (low &&& 0xffffffff00000000#64) |||
      (((low.extractLsb' 0 32) + 1#32).zeroExtend 64 &&& 0x00000000ffffffff#64) = _
  have highMask : low &&& 0xffffffff00000000#64 = low >>> (32 : Nat) <<< (32 : Nat) := by bv_kernel
  have lowMask (v : BitVec 32) : v.zeroExtend 64 &&& 0x00000000ffffffff#64 = v.zeroExtend 64 := by bv_kernel
  rw [highMask, lowMask, counterJoin]

theorem increment_replay (base : BitVec 64) (s : Arm64.State) (mode : CTRIncrement)
    (pc : s.pc = base + BitVec.ofNat 64 (incrementOffset mode))
    (loaded : ((routineImage ctrXorInstructions) base).CodeLoaded s.mem)
    (running : s.status = .Running) :
    let out := runDecoded (incrementCode mode) s
    counterRegisters out = (counterRegisters s).advance mode ∧
      ∃ events, Replay ((routineImage ctrXorInstructions) base) s (incrementCode mode) events out := by
  have effect (m : CTRIncrement) :
      let out := runDecoded (incrementCode m) s
      counterRegisters out = (counterRegisters s).advance m ∧
        out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 8#64 := by
    cases m
    · exact increment_full_effect s
    · exact increment_low32_effect s
  exact ⟨(effect mode).1,
    fragment_replay (increment_bound mode) pc loaded ((effect mode).2.2.1.trans running)⟩

end Crypto.AES128CTR.ARM64
