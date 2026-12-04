import Models.X25519InvertImage
import Reference.X25519Invert
import Proofs.X25519Invert.ARM64Program
import Proofs.ARM64.ImportedInterleavingModel

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def variableShift : Arm64.Instr := .dataProc2 .W64 .LSRV .x9 .x9 .x20

def skipProduct : Arm64.Instr := .tbz .W32 false .x9 0 20

theorem exponentImage_value :
    EthLib.Base.ByteOrder.ofLE (⟨exponentBytes, rfl⟩ : Crypto.X25519.Add.FieldElement) = exponent :=
  by decide +kernel

theorem shift_effect (s : Arm64.State) :
    execute variableShift s =
      (s.writeReg64 .x9 (s.readReg64 .x9 >>> ((s.readReg64 .x20).toNat % 64))).advancePC := rfl

theorem skip_effect (s : Arm64.State) :
    execute skipProduct s =
      if (s.readReg64 .x9).getLsbD 0 then s.advancePC else s.setPC (s.pc + 20#64) := by
  change (if (s.readReg64 .x9).getLsbD 0 == false then s.setPC (s.pc + 20#64) else s.advancePC) = _
  cases (s.readReg64 .x9).getLsbD 0 <;> rfl

theorem exponent_branch (s : Arm64.State) {index : Nat} (range : index < 255)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 index)
    (limb : s.readReg64 .x9 = exponentWord (index / 64)) :
    (execute skipProduct (execute variableShift s)).pc =
      if exponent.testBit index then s.pc + 8#64 else s.pc + 24#64 := by
  let shifted := execute variableShift s
  have counterNat : (s.readReg64 .x20).toNat = index := by
    rw [counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index < 2 ^ 64)]
  have result : shifted.readReg64 .x9 = exponentWord (index / 64) >>> (index % 64) := by
    dsimp only [shifted]
    rw [shift_effect, reg_advance]
    change s.readReg64 .x9 >>> ((s.readReg64 .x20).toNat % 64) = _
    rw [limb, counterNat]
  have bit : (shifted.readReg64 .x9).getLsbD 0 = exponent.testBit index := by
    rw [result, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact exponentBit index range
  have pc : shifted.pc = s.pc + 4 := by
    dsimp only [shifted]
    rw [shift_effect, pc_advance]
    rfl
  change (execute skipProduct shifted).pc = _
  rw [skip_effect, bit]
  split <;> simp [pc, pc_advance, Arm64.State.setPC, BitVec.add_assoc]

theorem variableShift_projection (s : Arm64.State) :
    CPUProjection (execute variableShift s) = execute variableShift (CPUProjection s) := by
  cases s
  rfl

theorem skipProduct_projection (s : Arm64.State) :
    CPUProjection (execute skipProduct s) = execute skipProduct (CPUProjection s) := by
  rw [skip_effect, skip_effect, projection_read64, projection_pc]
  split <;> cases s <;> rfl

theorem variableShift_memory (s : Arm64.State) : (execute variableShift s).mem = s.mem := by
  rw [shift_effect]
  rfl

theorem skipProduct_memory (s : Arm64.State) : (execute skipProduct s).mem = s.mem := by
  rw [skip_effect]
  split <;> rfl

theorem variableShift_global (s : Arm64.State) : GlobalTail (execute variableShift s) = GlobalTail s := by
  rw [shift_effect]
  cases s
  rfl

theorem skipProduct_global (s : Arm64.State) : GlobalTail (execute skipProduct s) = GlobalTail s := by
  rw [skip_effect]
  split <;> cases s <;> rfl

end Crypto.X25519.Invert.ARM64
