import Proofs.P256PointAffine.ARMFrame
import Proofs.P256PointAffine.Arithmetic
import Proofs.P256ModPow.ARMResult
import Proofs.P256ModPow.ARMPublicCall
import Proofs.BlsFp12Mul.ARMViewReplay

namespace Crypto.P256.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs wordAt)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_pc view_live view_sp view_reg restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)

set_option maxHeartbeats 7500000
set_option maxRecDepth 18000

noncomputable def powerView (base : BitVec 64) (s : State) : State :=
  view (Crypto.P256.ModPow.ARM64.scopeAt (powerBase base) s) s

theorem view_limbs (scope : Crypto.Baseline.BorrowScope) (s : State) (address : BitVec 64) :
    readLimbs (view scope s).mem address = readLimbs s.mem address := by
  simp only [readLimbs, wordAt, view_mem, restricted_read64]

theorem read_power_result {base : BitVec 64} (c : Crypto.P256.ModPow.ARM64.Invocation base) (z : Nat)
    (modulus : Crypto.P256.ModPow.ARM64.modulusValue c.cpu = prime) (input : Crypto.P256.ModPow.ARM64.originalBase c.cpu = z)
    (power : Crypto.P256.ModPow.ARM64.exponentInput c.cpu = exponent) :
    (readLimbs c.returned.mem (c.cpu.readReg64 .x0)).value =
      Crypto.P256.ModPow.referenceValue prime z exponent := by
  have modulusFit : Crypto.P256.ModPow.ARM64.modulusValue c.cpu < 256 ^ 32 :=
    (readLimbs c.cpu.mem (c.cpu.readReg64 .x3)).value_lt
  have inputFit : Crypto.P256.ModPow.ARM64.originalBase c.cpu < 256 ^ 32 := (Crypto.P256.ModPow.ARM64.baseInput c.cpu).value_lt
  have exponentFit : Crypto.P256.ModPow.ARM64.exponentInput c.cpu < 256 ^ 32 :=
    (readLimbs c.cpu.mem (c.cpu.readReg64 .x2)).value_lt
  have actual := congrArg ofLE (c.result_bytes (fun _ _ => rfl))
  have fits : (readLimbs c.returned.mem (c.cpu.readReg64 .x0)).value < 256 ^ 32 := (readLimbs c.returned.mem (c.cpu.readReg64 .x0)).value_lt
  have resultFit : Crypto.P256.ModPow.referenceValue prime z exponent < 256 ^ 32 := by
    unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
    exact (Nat.mod_lt _ (by decide : 0 < prime)).trans (by decide +kernel)
  rw [Crypto.P256.ModPow.ARM64.Invocation.expected, Crypto.P256.ModPow.referenceBytes] at actual
  simp only [ofLE_toLE, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt modulusFit, Nat.mod_eq_of_lt inputFit,
    Nat.mod_eq_of_lt exponentFit] at actual
  simpa only [modulus, input, power, Nat.mod_eq_of_lt resultFit] using actual

structure Powered (base : BitVec 64) (s t : State) (z : Nat) : Prop where
  value : (readLimbs t.mem (s.readReg64 .x0)).value = Crypto.P256.ModPow.referenceValue prime z exponent
  frame : FrameRegisters s t
  pc : t.pc = s.readReg64 .lr
  live : t.status = .Running
  memory : ∀ p, ¬(Crypto.P256.ModPow.ARM64.scopeAt (powerBase base) s).exclusive p → t.mem.cells p = s.mem.cells p

theorem execute_power {base : BitVec 64} (s : State) (c : Crypto.P256.ModPow.ARM64.Invocation (powerBase base)) (z : Nat)
    (entry : c.cpu = powerView base s)
    (modulus : Crypto.P256.ModPow.ARM64.modulusValue c.cpu = prime) (input : Crypto.P256.ModPow.ARM64.originalBase c.cpu = z)
    (power : Crypto.P256.ModPow.ARM64.exponentInput c.cpu = exponent) :
    ∃ t, LinkedExecution (imageAt base) s c.trace t ∧ Powered base s t z := by
  obtain ⟨t, path, related, keeps⟩ := restore_linked_path c.execution s entry
  have value := read_power_result c z modulus input power
  rw [entry, related] at value
  simp only [powerView, view_reg, view_limbs] at value
  have stack := c.returned_stack
  have x19 := c.restore_register 2
  have x20 := c.restore_register 3
  have x28 := c.restore_register 11
  have pc := c.returned_pc
  have status := c.returned_status
  rw [entry, related] at stack x19 x20 x28 pc
  rw [related] at status
  exact ⟨t, embed_power path, value,
    ⟨by simpa only [powerView, view_sp] using stack, by simpa only [powerView, view_reg] using x20,
      by simpa only [powerView, view_reg] using x19, by simpa only [powerView, view_reg] using x28⟩,
    by simpa only [powerView, view_pc, view_reg] using pc,
    by simpa only [view_live] using status, keeps⟩

end Crypto.P256.PointAffine.ARM64
