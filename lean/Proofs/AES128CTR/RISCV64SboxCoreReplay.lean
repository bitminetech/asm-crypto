import Proofs.AES128CTR.RISCV64SboxCore
import Proofs.AES128CTR.RISCV64SboxMultiplyReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

structure SboxWorkspacePermissions (s : CPU) : Prop where
  read : ∀ (slot : Fin 4) (i : Fin 8),
    (Access.read (sboxSlotBase s slot + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  write : ∀ (slot : Fin 4) (i : Fin 8),
    (Access.write (sboxSlotBase s slot + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true

private theorem save_data (s : CPU) (slot : Fin 4) (useResult : Bool) (permissions : SboxWorkspacePermissions s) :
    DataGrants (saveSboxCode useResult slot) s := by
  have fixed : FixedOperands [2#5] (saveSboxCode useResult slot) :=
    FixedOperands.of_check (by fin_cases slot <;> cases useResult <;> decide +kernel)
  have operands : (saveSboxCode useResult slot).filterMap Op.memoryOperand =
      (List.finRange 8).map (fun i => ⟨true, 2#5, BitVec.ofNat 64 (sboxSlot slot + 8 * i.val), .double⟩) := by
    fin_cases slot <;> cases useResult <;> decide +kernel
  apply DataGrants.of_fixed_operands _ _ _ fixed
  intro op hit a operand
  have listed : a ∈ (saveSboxCode useResult slot).filterMap Op.memoryOperand := List.mem_filterMap.mpr ⟨op, hit, operand⟩
  rw [operands] at listed
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp listed
  change (Access.write (s.reg 2#5 + BitVec.ofNat 64 (sboxSlot slot + 8 * i.val)) .double).permitted s.mem = true
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact permissions.write slot i

private def sboxOperationEvents (s : CPU) : SboxOperation → List (List Access)
  | .multiply slot => observations (multiplyPrep slot) s ++ multiplicationEvents (runDecoded (multiplyPrep slot) s) 8
  | op => observations (sboxOperationCode op) s

private def sboxOperationsEvents (s : CPU) : List SboxOperation → List (List Access)
  | [] => []
  | op :: tail => sboxOperationEvents s op ++ sboxOperationsEvents (runSboxOperation s op) tail

def sboxCoreEvents (s : CPU) : List (List Access) := sboxOperationsEvents s sboxOperations

private def checkSboxOperation (off : Nat) : SboxOperation → Bool
  | .multiply slot =>
    checkFragment .sbox off (multiplyPrep slot) &&
      (List.finRange 4).any (fun site => decide (multiplyOffsets.get site = off + 22))
  | op => checkFragment .sbox off (sboxOperationCode op)

private def checkSboxCore : Nat → List SboxOperation → Bool
  | _, [] => true
  | off, op :: tail => checkSboxOperation off op && checkSboxCore (off + sboxSpan op) tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem sbox_core_fragments_checked : checkSboxCore 0x2e sboxOperations = true := by
  decide +kernel

private theorem sbox_operation_native (base : BitVec 64) (s : CPU) (op : SboxOperation) (off : Nat)
    (checked : checkSboxOperation off op = true)
    (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 off)
    (permissions : SboxWorkspacePermissions s) (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (sboxOperationEvents s op) (runSboxOperation s op) ∧ (sboxOperationEvents s op).length ≤ 242 := by
  cases op with
  | square =>
    have data : DataGrants squareCode s := DataGrants.no_memory _ _ (by decide +kernel)
    have run := fragment_observed checked pc loaded entry data
    exact ⟨run, by simp only [sboxOperationEvents, observations_length]; decide⟩
  | save slot =>
    have run := fragment_observed checked pc loaded entry (save_data s slot (slot != 0) permissions)
    exact ⟨run, by simp only [sboxOperationEvents, observations_length]; fin_cases slot <;> decide⟩
  | copyResult =>
    have data : DataGrants copySboxResultCode s := DataGrants.no_memory _ _ (by decide +kernel)
    have run := fragment_observed checked pc loaded entry data
    exact ⟨run, by simp only [sboxOperationEvents, observations_length]; decide⟩
  | multiply slot =>
    simp only [checkSboxOperation, Bool.and_eq_true] at checked
    obtain ⟨site, _, matchPC⟩ := List.any_eq_true.mp checked.2
    have found : multiplyOffsets.get site = off + 22 := of_decide_eq_true matchPC
    have data : DataGrants (multiplyPrep slot) s := DataGrants.no_memory _ _ (by fin_cases slot <;> decide +kernel)
    have prep := fragment_observed checked.1 pc loaded entry data
    let ready := runDecoded (multiplyPrep slot) s
    have headSize : (multiplyPrep slot).length = 10 := by fin_cases slot <;> decide
    obtain ⟨_, _, index, coefficient, mem, _, _, cursor⟩ := multiply_prep_effect s slot
    have preparedPC : ready.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplyOffsets.get site) := by
      rw [show ready.pc = _ from cursor, pc, found, BitVec.ofNat_add, BitVec.add_assoc]
    have original (i : Nat) (within : i < 8) :
        (Access.read (ready.reg 14#5 + BitVec.ofNat 64 (8 * i)) .double).permitted ready.mem = true := by
      rw [show ready.reg 14#5 = _ from coefficient, show ready.mem = _ from mem]
      exact permissions.read slot ⟨i,within⟩
    obtain ⟨core, count⟩ := sbox_multiplication_observed base site ready 8 (by decide) (fun _ => index)
      preparedPC original (prep.keeps_code loaded) (prep.keeps_exec entry)
    refine ⟨prep.append core, ?_⟩
    simp only [sboxOperationEvents, List.length_append, observations_length, headSize]
    change 10 + (multiplicationEvents ready 8).length ≤ _
    rw [count]

set_option maxRecDepth 8192 in
private theorem sbox_operations_native (base : BitVec 64) (s : CPU) (ops : List SboxOperation) (off : Nat)
    (checked : checkSboxCore off ops = true)
    (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 off)
    (permissions : SboxWorkspacePermissions s) (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (sboxOperationsEvents s ops) (ops.foldl runSboxOperation s) ∧
      (sboxOperationsEvents s ops).length ≤ 242 * ops.length := by
  induction ops generalizing s off with
  | nil => exact ⟨.nil s, Nat.le_refl 0⟩
  | cons op tail ih =>
    simp only [checkSboxCore, Bool.and_eq_true] at checked
    obtain ⟨front, first⟩ := sbox_operation_native base s op off checked.1 pc permissions loaded entry
    let next := runSboxOperation s op
    obtain ⟨_, reg, cursor⟩ := sbox_operation_effect s op
    have nextPC : next.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (off + sboxSpan op) := by
      rw [show next.pc = _ from cursor, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have slotBase (slot : Fin 4) : sboxSlotBase next slot = sboxSlotBase s slot := by
      rw [sboxSlotBase, sboxSlotBase, reg.stack]
    have rest : SboxWorkspacePermissions next := by
      constructor
      · intro slot i
        rw [slotBase]
        exact front.permitted_after _ (permissions.read slot i)
      · intro slot i
        rw [slotBase]
        exact front.permitted_after _ (permissions.write slot i)
    obtain ⟨ran, length⟩ := ih next (off + sboxSpan op) checked.2 nextPC rest (front.keeps_code loaded) (front.keeps_exec entry)
    refine ⟨front.append ran, ?_⟩
    rw [sboxOperationsEvents, List.length_append, List.length_cons, Nat.mul_succ]
    change (sboxOperationEvents s op).length + (sboxOperationsEvents next tail).length ≤ _
    omega

theorem sbox_core_native_observed (base : BitVec 64) (s : CPU)
    (pc : s.pc = CtrRoutine.sbox.address base + 0x2e#64)
    (permissions : SboxWorkspacePermissions s) (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (sboxCoreEvents s) (executeSboxCore s) ∧ (sboxCoreEvents s).length ≤ 242 * sboxOperations.length :=
  sbox_operations_native base s sboxOperations 0x2e sbox_core_fragments_checked pc permissions loaded entry

theorem sbox_core_native (base : BitVec 64) (s : CPU)
    (pc : s.pc = CtrRoutine.sbox.address base + 0x2e#64)
    (permissions : SboxWorkspacePermissions s) (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (executeSboxCore s) ∧ events.length ≤ 242 * sboxOperations.length :=
  ⟨_, sbox_core_native_observed base s pc permissions loaded entry⟩

def sboxPublicRegisters : List Crypto.RISCV64.Reg := [0#5, 1#5, 2#5, 10#5]

set_option maxRecDepth 8192 in
private theorem sbox_operation_public (op : SboxOperation) {s t : CPU}
    (same : PublicFlow sboxPublicRegisters s t) :
    sboxOperationEvents s op = sboxOperationEvents t op ∧
      PublicFlow sboxPublicRegisters (runSboxOperation s op) (runSboxOperation t op) := by
  cases op with
  | square => exact public_fragment (ops := squareCode) (by decide +kernel) same
  | save slot =>
    exact public_fragment (ops := saveSboxCode (slot != 0) slot) (by fin_cases slot <;> decide +kernel) same
  | copyResult => exact public_fragment (ops := copySboxResultCode) (by decide +kernel) same
  | multiply slot =>
    have prepared := public_fragment (ops := multiplyPrep slot) (selected := [0#5, 1#5, 2#5, 10#5, 13#5, 14#5])
      (by fin_cases slot <;> decide +kernel) same
    have mixed := multiplication_public_trace 8 prepared.2
    exact ⟨congrArg₂ List.append prepared.1 mixed.1, mixed.2.pc, fun r member => mixed.2.regs r (by
      simp only [sboxPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> decide +kernel)⟩

private theorem sbox_operations_public (ops : List SboxOperation) {s t : CPU}
    (same : PublicFlow sboxPublicRegisters s t) :
    sboxOperationsEvents s ops = sboxOperationsEvents t ops ∧
      PublicFlow sboxPublicRegisters (ops.foldl runSboxOperation s) (ops.foldl runSboxOperation t) := by
  induction ops generalizing s t with
  | nil => exact ⟨rfl, same⟩
  | cons op tail ih =>
    have head := sbox_operation_public op same
    have rest := ih head.2
    exact ⟨congrArg₂ List.append head.1 rest.1, rest.2⟩

theorem sbox_core_public_trace {s t : CPU} (same : PublicFlow sboxPublicRegisters s t) :
    sboxCoreEvents s = sboxCoreEvents t ∧ PublicFlow sboxPublicRegisters (executeSboxCore s) (executeSboxCore t) :=
  sbox_operations_public _ same

end Crypto.AES128CTR.RISCV64
