import Proofs.BlsFp2Inverse.RISCVMulWindows
import Proofs.BlsFp2Inverse.RISCVAddNeg
import Proofs.BlsFp2Inverse.RISCVMulCertificate

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded observations run_core run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.BlsFp2Inverse.ARM64 (valueAt MemoryStep)
open Crypto.BlsFp2Mul (FieldWrite)
open Crypto.BlsFpNeg (modulus Words)
open Crypto.BlsFpMul.RISCV64 (readLimbs writeLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (Footprints SerialResult)
open Crypto.Kzg.FrMul.RISCV64 (save_outside)

set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

private theorem value_formula (site : Site) (kind : site.operation = .multiply)
    (ops : ScalarOperators) (read : Slot → Nat) :
    site.eval ops read = ops.mul (read (leftSlot site)) (read (rightSlot site)) := by
  cases site <;> simp [Site.operation] at kind
  all_goals rfl

private theorem multiply_field {entry out : CPU} {answer : Words}
    (result : SerialResult entry out answer) (valid : (Crypto.BlsFp2Mul.fieldRegion (entry.reg 12)).Valid) :
    FieldWrite (Crypto.Kzg.FrMul.RISCV64.savedMemory entry) out.mem (entry.reg 12) answer := by
  have stored := FieldWrite.of_store (Crypto.Kzg.FrMul.RISCV64.savedMemory entry) (entry.reg 12) answer valid
  have written : out.mem = Crypto.BlsFpNeg.ARM64.writeWords (Crypto.Kzg.FrMul.RISCV64.savedMemory entry) (entry.reg 12) answer :=
    result.memory
  exact written.symm ▸ stored

attribute [local irreducible] Crypto.Kzg.FrMul.RISCV64.savedMemory readLimbs in
theorem multiply_memory {base : Addr} {c : Invocation base} {s entry : CPU} {site : Site}
    (kind : site.operation = .multiply)
    (regs : ChildRegisters site base c.cpu s entry)
    (foot : Footprints entry) {out : CPU} {answer : Words}
    (result : SerialResult entry out answer) :
    MemoryStep (layout c.cpu) (nestedFrame c.cpu) site s.mem out.mem := by
  have p := binary_operands (.inl kind) regs
  have operands := binary_sites site (.inl kind)
  have source1 := tracked_source site _ operands.1
  have source2 := tracked_source site _ operands.2
  have a := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside entry foot.stack
    (Crypto.BlsFpMul.RISCV64.StandardCall.leftRegion entry) foot.left foot.leftSeparate (by change 48 ≤ 48; decide)
  have b := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside entry foot.stack
    (Crypto.BlsFpMul.RISCV64.StandardCall.rightRegion entry) foot.right foot.rightSeparate (by change 48 ≤ 48; decide)
  change readLimbs (Crypto.Kzg.FrMul.RISCV64.savedMemory entry) (entry.reg 10) = readLimbs entry.mem (entry.reg 10) at a
  change readLimbs (Crypto.Kzg.FrMul.RISCV64.savedMemory entry) (entry.reg 11) = readLimbs entry.mem (entry.reg 11) at b
  have left : (readLimbs (Crypto.Kzg.FrMul.RISCV64.savedMemory entry) (entry.reg 10)).value = valueAt (layout c.cpu) s.mem (leftSlot site) := by
    have same : readLimbs entry.mem (entry.reg 10) = readLimbs s.mem ((leftSlot site).area (layout c.cpu)).base :=
      congrArg₂ readLimbs regs.memory p.left
    exact (congrArg Words.value (a.trans same)).trans (@slot_value (layout c.cpu) s.mem (leftSlot site) source1)
  have right : (readLimbs (Crypto.Kzg.FrMul.RISCV64.savedMemory entry) (entry.reg 11)).value = valueAt (layout c.cpu) s.mem (rightSlot site) := by
    have same : readLimbs entry.mem (entry.reg 11) = readLimbs s.mem ((rightSlot site).area (layout c.cpu)).base :=
      congrArg₂ readLimbs regs.memory p.right
    exact (congrArg Words.value (b.trans same)).trans (@slot_value (layout c.cpu) s.mem (rightSlot site) source2)
  have value : answer.value = site.value (valueAt (layout c.cpu) s.mem) := by
    rw [Site.value, value_formula _ kind]
    exact result.refer.trans (congrArg₂ Crypto.BlsFpMul.referenceValue left right)
  have valid : (Crypto.BlsFp2Mul.fieldRegion (entry.reg 12)).Valid := by
    rw [p.result, slot_shape]
    exact slot_valid (valid_layout c) _ (tracked_destination site)
  have stored := multiply_field result valid
  rw [p.result] at stored
  apply field_step (s := s) (t := out) stored value
  intro q outside
  have same := save_outside entry foot.stack q (fun h => outside (mul_stack_inside p.stack q h))
  exact same.trans (congrArg (fun m : Arm64.Memory => m.cells q) regs.memory)

theorem multiply_stage {base : Addr} {c : Invocation base} {s : CPU} (site : Site)
    (kind : site.operation = .multiply) (ready : Ready c site s)
    (right : valueAt (layout c.cpu) s.mem (rightSlot site) < modulus) :
    let out := runDecoded mulCode (entered site s)
    Native c s (mulTrace site s) out ∧ Stage c site s out := by
  let entry := entered site s
  let out := runDecoded mulCode entry
  obtain ⟨leading, ctx, regs⟩ := start_site ready
  have params := binary_operands (.inl kind) regs
  have rightBound : (readLimbs entry.mem (entry.reg 11)).value < modulus := by
    rw [params.right, regs.memory, slot_value _ (tracked_source site _ (binary_sites site (.inl kind)).2)]
    exact right
  have foot := multiply_footprints kind regs
  have input := multiply_inputs kind regs ctx rightBound
  obtain ⟨answer, result⟩ := Crypto.BlsFpMul.RISCV64.StandardCall.serial_effect entry input
  have grants := (core_grants _ _).mpr (Crypto.BlsFpMul.RISCV64.StandardCall.call_grants entry (multiply_grants kind regs ctx))
  have pc : entry.pc = codeBase base .multiply := by rw [show entry.pc = _ from regs.pc, child_target, kind]
  have run : Replay (codeBytes .multiply) (codeBase base .multiply) entry (observations mulCode entry) out :=
    fragment_replay mul_checked (by simpa using pc) (ctx.mapped.encoded .multiply) (ctx.mapped.grants c .multiply) grants
  have outEquals : out = Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode entry := run_core _ _
  have facts : SerialResult entry out answer := outEquals.symm ▸ result
  have memory := multiply_memory kind regs foot facts
  refine ⟨.append leading (.segment (i := .multiply) ctx mul_sail run),
    finish_stage ready (ctx.advance run) regs ?_ ?_ (multiply_kept _ _ foot result) memory⟩
  · exact facts.stack
  · exact facts.pc

end Crypto.BlsFp2Inverse.RISCV64
