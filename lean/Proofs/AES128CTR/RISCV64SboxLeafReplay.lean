import Proofs.AES128CTR.RISCV64SboxCoreReplay
import Proofs.AES128CTR.RISCV64SboxLeaf

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

structure SboxPermissions (s : CPU) : Prop where
  stackRead : ∀ i : Fin 40, (Access.read (sboxStack s + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  stackWrite : ∀ i : Fin 40, (Access.write (sboxStack s + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  dataRead : ∀ i : Fin 8, (Access.read (laneAddress s i) .double).permitted s.mem = true
  dataWrite : ∀ i : Fin 8, (Access.write (laneAddress s i) .double).permitted s.mem = true

private def sboxAffine : List Op := (List.finRange 8).flatMap affineLaneCode

private def sboxEntryEvents (s : CPU) : List (List Access) :=
  observations sboxFrameSave s ++ observations sboxLoadInputs (runDecoded sboxFrameSave s)

private def sboxBodyEvents (s : CPU) : List (List Access) :=
  sboxCoreEvents s ++ observations sboxAffine (executeSboxCore s)

def sboxEvents (s : CPU) : List (List Access) :=
  let ready := sboxEntry s
  (sboxEntryEvents s ++ sboxBodyEvents ready) ++ observations sboxFrameRestore (executeSboxBody ready)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem sbox_leaf_fragments_checked :
    checkFragment .sbox 0 sboxFrameSave = true ∧ checkFragment .sbox 0x12 sboxLoadInputs = true ∧
    checkFragment .sbox 0x462 sboxAffine = true ∧ checkFragment .sbox 0x502 sboxFrameRestore = true := by
  decide +kernel

private def sboxReserve : Op := .core (Crypto.Poly1305.RISCV64.scalar (.addi 2 2 (-320#64)) 2)

private theorem frame_save_data (s : CPU) (p : SboxPermissions s) : DataGrants sboxFrameSave s := by
  have split : sboxFrameSave = sboxReserve :: sboxFrameSave.drop 1 := by decide +kernel
  rw [split]
  let ready := sboxReserve.step s
  have stack : ready.reg 2#5 = sboxStack s := by
    change ((s.advance 2).put 2#5 (s.reg 2#5 + (-320#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_pos rfl, sboxStack, BitVec.sub_eq_add_neg]
  have memory : ready.mem = s.mem := rfl
  refine ⟨rfl, DataGrants.of_plane_words _ ready 2#5 256 true (FixedOperands.of_check (by decide +kernel)) (by decide +kernel) ?_⟩
  intro i
  change (Access.write (ready.reg 2#5 + BitVec.ofNat 64 (256 + 8 * i.val)) .double).permitted ready.mem = true
  rw [stack, memory, show 256 + 8 * i.val = 8 * (32 + i.val) by omega]
  exact p.stackWrite ⟨32 + i.val, by have := i.isLt; omega⟩

private theorem frame_input_data (s : CPU) (granted : ∀ i : Fin 8,
    (Access.read (laneAddress s i) .double).permitted s.mem = true) : DataGrants sboxLoadInputs s := by
  apply DataGrants.of_plane_words _ s 10#5 0 false (FixedOperands.of_check (by decide +kernel)) (by decide +kernel)
  intro i
  simpa only [DataOperand.access, if_false, Bool.false_eq_true, Nat.zero_add, laneAddress] using granted i

private theorem affine_data (s : CPU)
    (granted : ∀ i : Fin 8, (Access.write (laneAddress s i) .double).permitted s.mem = true) : DataGrants sboxAffine s := by
  apply DataGrants.of_plane_words _ s 10#5 0 true (FixedOperands.of_check (by decide +kernel)) (by decide +kernel)
  intro i
  simpa only [DataOperand.access, if_true, Nat.zero_add, laneAddress] using granted i

private theorem frame_restore_data (s : CPU) (granted : ∀ i : Fin 8,
    (Access.read (s.reg 2#5 + BitVec.ofNat 64 (256 + 8 * i.val)) .double).permitted s.mem = true) :
    DataGrants sboxFrameRestore s := by
  have split : sboxFrameRestore = sboxFrameRestore.take 8 ++ sboxFrameRestore.drop 8 := (List.take_append_drop 8 _).symm
  rw [split, data_grants_append]
  exact ⟨DataGrants.of_plane_words _ s 2#5 256 false (FixedOperands.of_check (by decide +kernel)) (by decide +kernel) granted,
    DataGrants.no_memory _ _ (by decide +kernel)⟩

private theorem affine_replay_shape (s : CPU) (indices : List (Fin 8)) :
    runDecoded (indices.flatMap affineLaneCode) s = indices.foldl runAffineLane s := by
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [List.flatMap_cons, run_append, List.foldl_cons]
    exact ih (runAffineLane s i)

private theorem pc_advance (base : BitVec 64) (off bytes : Nat) :
    CtrRoutine.sbox.address base + BitVec.ofNat 64 off + BitVec.ofNat 64 bytes =
      CtrRoutine.sbox.address base + BitVec.ofNat 64 (off + bytes) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

attribute [local irreducible] sboxEntry executeSboxCore executeSboxBody

set_option maxRecDepth 8192 in
private theorem sbox_body_native (base : BitVec 64) (s : CPU)
    (pc : s.pc = CtrRoutine.sbox.address base + 0x2e#64)
    (workspace : SboxWorkspacePermissions s)
    (writes : ∀ i : Fin 8, (Access.write (laneAddress s i) .double).permitted s.mem = true)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (sboxBodyEvents s) (executeSboxBody s) ∧
      (executeSboxBody s).pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 0x502 ∧
      (sboxBodyEvents s).length ≤ 44 + 242 * sboxOperations.length := by
  let core := executeSboxCore s
  obtain ⟨coreRun, coreSize⟩ := sbox_core_native_observed base s pc workspace code entry
  obtain ⟨_, coreRegs, cursor⟩ := sbox_core_effect s
  have affinePC : core.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 0x462 := by
    rw [show core.pc = _ from cursor, pc, pc_advance base 0x2e 1076]
  have granted (i : Fin 8) : (Access.write (laneAddress core i) .double).permitted core.mem = true := by
    rw [laneAddress, show core.reg 10#5 = _ from coreRegs.output]
    exact coreRun.permitted_after _ (writes i)
  have applied := fragment_observed sbox_leaf_fragments_checked.2.2.1 affinePC
    (coreRun.keeps_code code) (coreRun.keeps_exec entry) (affine_data core granted)
  have path : runDecoded sboxAffine core = executeSboxBody s := by
    simp only [sboxAffine, affine_replay_shape, core, executeSboxBody]
  have advances := linear_run_pc sboxAffine core (by decide +kernel)
  rw [path, affinePC, show (sboxAffine.map Op.width).sum = 160 by decide +kernel, pc_advance base 0x462 160] at advances
  rw [path] at applied
  refine ⟨coreRun.append applied, advances, ?_⟩
  simp only [sboxBodyEvents, List.length_append, observations_length, show sboxAffine.length = 44 by decide +kernel]
  omega

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
private theorem sbox_enter_native (base : BitVec 64) (s : CPU) (pc : s.pc = CtrRoutine.sbox.address base)
    (permissions : SboxPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (sboxEntryEvents s) (sboxEntry s) ∧ (sboxEntryEvents s).length = 17 ∧
      (sboxEntry s).pc = CtrRoutine.sbox.address base + 0x2e#64 ∧
      (sboxEntry s).reg 2#5 = sboxStack s ∧ (sboxEntry s).reg 10#5 = s.reg 10#5 := by
  let saved := runDecoded sboxFrameSave s
  let ready := sboxEntry s
  have start : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 0 := by rw [pc]; exact (BitVec.add_zero _).symm
  have frame := fragment_observed sbox_leaf_fragments_checked.1 start code entry (frame_save_data s permissions)
  obtain ⟨_, savePC, saveStack, _, savePtr⟩ := sbox_save_effect s
  have declared : saved.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 0x12 := by rw [show saved.pc = _ from savePC, pc]
  have values (i : Fin 8) : (Access.read (laneAddress saved i) .double).permitted saved.mem = true := by
    rw [laneAddress, show saved.reg 10#5 = _ from savePtr]
    exact frame.permitted_after _ (permissions.dataRead i)
  have inputRun := fragment_observed sbox_leaf_fragments_checked.2.1 declared
    (frame.keeps_code code) (frame.keeps_exec entry) (frame_input_data saved values)
  obtain ⟨_, _, setupPC, setupStack, _, setupPtr⟩ := sbox_inputs_effect saved
  have initialized : CtrNativeRun base s (sboxEntryEvents s) ready := by
    simpa only [ready, sboxEntry, saved] using frame.append inputRun
  have entryStack : ready.reg 2#5 = sboxStack s := by
    simpa only [ready, sboxEntry, saved] using setupStack.trans saveStack
  have entryPtr : ready.reg 10#5 = s.reg 10#5 := by
    simpa only [ready, sboxEntry, saved] using setupPtr.trans savePtr
  have bodyPC : ready.pc = CtrRoutine.sbox.address base + 0x2e#64 := by
    have cursor : ready.pc = saved.pc + 28#64 := by simpa only [ready, sboxEntry] using setupPC
    rw [cursor, declared, pc_advance base 0x12 28]
  refine ⟨initialized, ?_, bodyPC, entryStack, entryPtr⟩
  simp only [sboxEntryEvents, List.length_append, observations_length]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
theorem sbox_leaf_native_observed (base : BitVec 64) (s : CPU) (pc : s.pc = CtrRoutine.sbox.address base)
    (permissions : SboxPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (sboxEvents s) (executeSbox s) ∧ (sboxEvents s).length ≤ 71 + 242 * sboxOperations.length := by
  have checked := sbox_enter_native base s pc permissions code entry
  unfold executeSbox sboxEvents
  generalize sboxEntry s = ready at checked ⊢
  obtain ⟨initialized, setupSize, bodyPC, entryStack, entryPtr⟩ := checked
  let body := executeSboxBody ready
  have workspace : SboxWorkspacePermissions ready := by
    have location (slot : Fin 4) (i : Fin 8) : sboxSlotBase ready slot + BitVec.ofNat 64 (8 * i.val) =
        sboxStack s + BitVec.ofNat 64 (8 * (8 * slot.val + i.val)) := by
      rw [sboxSlotBase, entryStack, BitVec.add_assoc, ← BitVec.ofNat_add, sboxSlot]
      rw [show 64 * slot.val + 8 * i.val = 8 * (8 * slot.val + i.val) by omega]
    constructor
    · intro slot i
      rw [location]
      exact initialized.permitted_after _ (permissions.stackRead ⟨8 * slot.val + i.val, by have := slot.isLt; have := i.isLt; omega⟩)
    · intro slot i
      rw [location]
      exact initialized.permitted_after _ (permissions.stackWrite ⟨8 * slot.val + i.val, by have := slot.isLt; have := i.isLt; omega⟩)
  have writes (i : Fin 8) : (Access.write (laneAddress ready i) .double).permitted ready.mem = true := by
    rw [laneAddress, entryPtr]
    exact initialized.permitted_after _ (permissions.dataWrite i)
  obtain ⟨coreRun, atRestore, coreSize⟩ :=
    sbox_body_native base ready bodyPC workspace writes (initialized.keeps_code code) (initialized.keeps_exec entry)
  have throughBody := initialized.append coreRun
  have readsSaved (i : Fin 8) :
      (Access.read (body.reg 2#5 + BitVec.ofNat 64 (256 + 8 * i.val)) .double).permitted body.mem = true := by
    rw [show body.reg 2#5 = _ from (sbox_body_preserves ready).2.1, entryStack,
      show 256 + 8 * i.val = 8 * (32 + i.val) by omega]
    exact throughBody.permitted_after _ (permissions.stackRead ⟨32 + i.val, by have := i.isLt; omega⟩)
  have finished := fragment_observed sbox_leaf_fragments_checked.2.2.2 atRestore
    (throughBody.keeps_code code) (throughBody.keeps_exec entry) (frame_restore_data body readsSaved)
  refine ⟨throughBody.append finished, ?_⟩
  simp only [List.length_append, observations_length, setupSize, show sboxFrameRestore.length = 10 by decide +kernel]
  omega

theorem sbox_leaf_native (base : BitVec 64) (s : CPU) (pc : s.pc = CtrRoutine.sbox.address base)
    (permissions : SboxPermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (executeSbox s) ∧ events.length ≤ 71 + 242 * sboxOperations.length :=
  ⟨_, sbox_leaf_native_observed base s pc permissions code entry⟩

set_option maxRecDepth 8192 in
theorem sbox_leaf_public_trace {s t : CPU} (same : PublicFlow sboxPublicRegisters s t) :
    sboxEvents s = sboxEvents t := by
  have saved := public_fragment (ops := sboxFrameSave) (selected := sboxPublicRegisters) (by decide +kernel) same
  have loaded := public_fragment (ops := sboxLoadInputs) (selected := sboxPublicRegisters) (by decide +kernel) saved.2
  have opened : PublicFlow sboxPublicRegisters (sboxEntry s) (sboxEntry t) := by
    simpa only [sboxEntry] using loaded.2
  have core := sbox_core_public_trace opened
  have affine := public_fragment (ops := sboxAffine) (selected := sboxPublicRegisters) (by decide +kernel) core.2
  have ready : PublicFlow sboxPublicRegisters (executeSboxBody (sboxEntry s)) (executeSboxBody (sboxEntry t)) := by
    simpa only [sboxAffine, affine_replay_shape, executeSboxBody] using affine.2
  have restored := public_fragment (ops := sboxFrameRestore) (selected := []) (by decide +kernel) ready
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append saved.1 loaded.1)
    (congrArg₂ List.append core.1 affine.1)) restored.1

end Crypto.AES128CTR.RISCV64
