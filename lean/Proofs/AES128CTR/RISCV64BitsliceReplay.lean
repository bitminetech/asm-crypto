import Proofs.AES128CTR.RISCV64BitsliceLeaf
import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

private def branchOffset (before : Bool) : Nat := if before then 0x76 else 0x350
private def axisBranch (before : Bool) : Op := if before then beforeBitslice else afterBitslice
private def address (base : BitVec 64) (offset : Nat) : BitVec 64 :=
  CtrRoutine.bitslice.address base + BitVec.ofNat 64 offset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem bitslice_fragments_checked :
    checkFragment .bitslice 0 leafEnterCode = true ∧
    checkFragment .bitslice 6 (maskSetupCode ++ loadBitsliceArguments) = true ∧
    checkFragment .bitslice 0x170 bitTransposeCode = true ∧
    checkFragment .bitslice 0x44a storeBitsliceResult = true ∧
    checkFragment .bitslice 0x46c leafLeaveCode = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem bitslice_branch_checked (before : Bool) :
    checkFragment .bitslice (branchOffset before) [axisBranch before] = true ∧
      checkFragment .bitslice (branchOffset before + 2) byteTransposeCode = true := by
  cases before <;> decide +kernel

private theorem address_plus (base : BitVec 64) (off width : Nat) :
    address base off + BitVec.ofNat 64 width = address base (off + width) := by
  simp only [address, BitVec.ofNat_add, BitVec.add_assoc]

private def axisTranspose (before : Bool) (s : CPU) : CPU :=
  if before then beforeTranspose s else afterTranspose s

private def performsByteTranspose (before : Bool) (s : CPU) : Prop :=
  if before then s.reg 11#5 ≠ 0#64 else s.reg 11#5 = 0#64

instance (before : Bool) (s : CPU) : Decidable (performsByteTranspose before s) := by
  cases before <;> unfold performsByteTranspose <;> simp only [if_true, if_false, Bool.false_eq_true] <;> infer_instance

private def axisEvents (before : Bool) (s : CPU) : List (List Access) :=
  let branch := axisBranch before
  observations [branch] s ++ if performsByteTranspose before s then
    observations byteTransposeCode (branch.step s) else []

private def bitsliceTransformEvents (s : CPU) : List (List Access) :=
  let bytes := beforeTranspose s
  let bits := runDecoded bitTransposeCode bytes
  (axisEvents true s ++ observations bitTransposeCode bytes) ++ axisEvents false bits

private def bitsliceCoreEvents (s : CPU) : List (List Access) :=
  let read := maskSetupCode ++ loadBitsliceArguments
  let loaded := runDecoded loadBitsliceArguments (runDecoded maskSetupCode s)
  (observations read s ++ bitsliceTransformEvents loaded) ++ observations storeBitsliceResult (transformBitslice loaded)

def bitsliceEvents (s : CPU) : List (List Access) :=
  let entered := runDecoded leafEnterCode s
  (observations leafEnterCode s ++ bitsliceCoreEvents entered) ++ observations leafLeaveCode (executeBitsliceCore entered)

private theorem axis_shape (before : Bool) (s : CPU) :
    axisTranspose before s =
      if performsByteTranspose before s then runDecoded byteTransposeCode ((axisBranch before).step s) else (axisBranch before).step s := by
  cases before <;> by_cases forward : s.reg 11#5 = 0#64 <;>
    simp [axisTranspose, performsByteTranspose, axisBranch, beforeTranspose, afterTranspose, forward]

private theorem axis_destination (before : Bool) (s : CPU) :
    ((axisBranch before).step s).pc = s.pc + (if performsByteTranspose before s then 2#64 else 250#64) := by
  cases before <;> by_cases forward : s.reg 11#5 = 0#64 <;>
    simp [axisBranch, performsByteTranspose, before_bitslice_effect, after_bitslice_effect, forward, Crypto.RISCV64.pc_advance]

private theorem byte_transpose_length : (byteTransposeCode.map Op.width).sum = 248 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem transpose_axis_native (base : BitVec 64) (s : CPU) (before : Bool)
    (pc : s.pc = address base (branchOffset before))
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (axisEvents before s) (axisTranspose before s) ∧
      (axisTranspose before s).pc = address base (branchOffset before + 250) ∧
      (axisEvents before s).length ≤ 1 + byteTransposeCode.length := by
  let tested := (axisBranch before).step s
  have checked := bitslice_branch_checked before
  have testData : DataGrants [axisBranch before] s := by cases before <;> exact ⟨rfl, True.intro⟩
  have ran : CtrNativeRun base s (observations [axisBranch before] s) tested := fragment_observed checked.1 pc code entry testData
  have cursor : tested.pc = _ := axis_destination before s
  rw [axis_shape]
  by_cases take : performsByteTranspose before s
  · rw [if_pos take]
    have short : tested.pc = address base (branchOffset before + 2) := by rw [cursor, if_pos take, pc, address_plus]
    have bytes : DataGrants byteTransposeCode tested := DataGrants.no_memory _ _ (by decide +kernel)
    have transposed := fragment_observed checked.2 short (ran.keeps_code code) (ran.keeps_exec entry) bytes
    have finished := linear_run_pc byteTransposeCode tested (by decide +kernel)
    rw [short, byte_transpose_length, address_plus] at finished
    have offset : branchOffset before + 2 + 248 = branchOffset before + 250 := by omega
    rw [axisEvents, if_pos take]
    exact ⟨ran.append transposed, by rwa [offset] at finished, by simp only [List.length_append, observations_length, List.length_singleton, Nat.le_refl]⟩
  · rw [if_neg take]
    rw [axisEvents, if_neg take, List.append_nil]
    refine ⟨ran, ?_, by simp only [observations_length, List.length_singleton]; omega⟩
    rw [cursor, if_neg take, pc, address_plus]

structure BitslicePermissions (s : CPU) : Prop where
  stackRead : ∀ i : Fin 2, (Access.read (leafStack s + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  stackWrite : ∀ i : Fin 2, (Access.write (leafStack s + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  dataRead : ∀ i : Fin 8, (Access.read (laneAddress s i) .double).permitted s.mem = true
  directionRead : (Access.read (s.reg 11#5) .double).permitted s.mem = true
  dataWrite : ∀ i : Fin 8, (Access.write (laneAddress s i) .double).permitted s.mem = true

private def scalar (op : Crypto.RISCV64.Op) : Op := .core (Crypto.Poly1305.RISCV64.scalar op 2)

private theorem enter_data (s : CPU) (rights : BitslicePermissions s) : DataGrants leafEnterCode s := by
  let reserve := scalar (.addi 2 2 (-16#64))
  let a := reserve.step s
  let store := scalar (.store .double 8 2 0)
  let b := store.step a
  have aSP : a.reg 2#5 = leafStack s := by
    change ((s.advance 2).put 2#5 (s.reg 2#5 + (-16#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Crypto.RISCV64.Reg) ≠ 0), if_pos rfl, leafStack, BitVec.sub_eq_add_neg]
  have bSP : b.reg 2#5 = a.reg 2#5 := rfl
  have aMem : a.mem = s.mem := rfl
  change DataGrants [reserve, store, scalar (.store .double 9 2 8)] s
  refine ⟨rfl, ?_, ?_, True.intro⟩
  · change ([Access.write (a.reg 2#5 + 0#64) .double]).all (Access.permitted a.mem) = true
    simp only [List.all_cons, List.all_nil, Bool.and_true, aSP, aMem]
    exact rights.stackWrite 0
  · change ([Access.write (b.reg 2#5 + 8#64) .double]).all (Access.permitted b.mem) = true
    simp only [List.all_cons, List.all_nil, Bool.and_true, bSP]
    apply store.permitted_after a
    rw [aSP, aMem]
    exact rights.stackWrite 1

private theorem leave_data (s : CPU)
    (first : (Access.read (s.reg 2#5 + 0#64) .double).permitted s.mem = true)
    (second : (Access.read (s.reg 2#5 + 8#64) .double).permitted s.mem = true) : DataGrants leafLeaveCode s := by
  let op := scalar (.load .double 8 2 0)
  let next := op.step s
  have stack : next.reg 2#5 = s.reg 2#5 := by
    change ((s.advance 2).put 8#5 _).reg 2#5 = _
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false]
  change DataGrants [op, scalar (.load .double 9 2 8), scalar (.addi 2 2 16), scalar .ret] s
  refine ⟨?_, ?_, rfl, rfl, True.intro⟩
  · change ([Access.read (s.reg 2#5 + 0#64) .double]).all (Access.permitted s.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true] using first
  · change ([Access.read (next.reg 2#5 + 8#64) .double]).all (Access.permitted next.mem) = true
    simp only [List.all_cons, List.all_nil, Bool.and_true, stack]
    exact op.permitted_after s _ second

private theorem lanes_data (s : CPU) (write : Bool) (grants : ∀ i : Fin 8,
    (if write then Access.write (laneAddress s i) .double else Access.read (laneAddress s i) .double).permitted s.mem = true) :
    DataGrants (if write then storeLanes else loadLanes) s := by
  apply DataGrants.of_plane_words _ s 10#5 0 write
  · exact FixedOperands.of_check (by cases write <;> decide +kernel)
  · cases write <;> decide +kernel
  · intro i
    simpa only [DataOperand.access, Nat.zero_add, laneAddress] using grants i

private theorem run_direction (s : CPU) :
    runDecoded [loadDirection] s = loadDirection.step s := rfl

attribute [local irreducible] transformBitslice executeBitsliceCore runDecoded

set_option maxRecDepth 8192 in
private theorem transpose_native (base : BitVec 64) (loaded : CPU)
    (pc : loaded.pc = address base (branchOffset true))
    (code : CtrCodeLoaded base loaded.mem) (entry : CodeExecutable base loaded) :
    CtrNativeRun base loaded (bitsliceTransformEvents loaded) (transformBitslice loaded) ∧
      (transformBitslice loaded).pc = address base 0x44a ∧
      (bitsliceTransformEvents loaded).length ≤ (1 + byteTransposeCode.length) + bitTransposeCode.length + (1 + byteTransposeCode.length) := by
  let bytes := beforeTranspose loaded
  let bits := runDecoded bitTransposeCode bytes
  let packed := transformBitslice loaded
  obtain ⟨first, afterAxis, firstSize⟩ :=
    transpose_axis_native base loaded true pc code entry
  have firstRun : CtrNativeRun base loaded (axisEvents true loaded) bytes := first
  have bitPC : bytes.pc = address base 0x170 := afterAxis
  have bitRun := fragment_observed bitslice_fragments_checked.2.2.1 bitPC
    (firstRun.keeps_code code) (firstRun.keeps_exec entry) (DataGrants.no_memory _ _ (by decide +kernel))
  have throughBits := firstRun.append bitRun
  have atSecond : bits.pc = address base (branchOffset false) := by
    have position := linear_run_pc bitTransposeCode bytes (by decide +kernel)
    rw [show bits.pc = _ from position, bitPC,
      show (bitTransposeCode.map Op.width).sum = 480 by decide +kernel, address_plus base 0x170 480]
    rfl
  obtain ⟨second, packedPC, secondSize⟩ :=
    transpose_axis_native base bits false atSecond (throughBits.keeps_code code) (throughBits.keeps_exec entry)
  have phase : packed = axisTranspose false bits := by simp only [packed, transformBitslice, bits, bytes, axisTranspose, if_false, Bool.false_eq_true]
  rw [← phase] at second packedPC
  have beforeStore := throughBits.append second
  refine ⟨beforeStore, packedPC, ?_⟩
  simp only [bitsliceTransformEvents, List.length_append, observations_length]
  change ((axisEvents true loaded).length + bitTransposeCode.length) + (axisEvents false bits).length ≤ _
  omega

set_option maxRecDepth 8192 in
private theorem bitslice_core_native (base : BitVec 64) (entered : CPU)
    (pc : entered.pc = address base 6)
    (reads : ∀ i : Fin 8, (Access.read (laneAddress entered i) .double).permitted entered.mem = true)
    (direction : (Access.read (entered.reg 11#5) .double).permitted entered.mem = true)
    (writes : ∀ i : Fin 8, (Access.write (laneAddress entered i) .double).permitted entered.mem = true)
    (code : CtrCodeLoaded base entered.mem) (entry : CodeExecutable base entered) :
    CtrNativeRun base entered (bitsliceCoreEvents entered) (executeBitsliceCore entered) ∧
      (bitsliceCoreEvents entered).length ≤ bitsliceInstructions.length - leafEnterCode.length - leafLeaveCode.length := by
  let masks := runDecoded maskSetupCode entered
  let loaded := runDecoded loadBitsliceArguments masks
  let packed := transformBitslice loaded
  obtain ⟨maskMem, cursor, maskPtr, maskMode, _, _⟩ := mask_setup_frame entered
  have granted (i : Fin 8) : (Access.read (laneAddress masks i) .double).permitted masks.mem = true := by
    rw [laneAddress, show masks.reg 10#5 = _ from maskPtr, show masks.mem = _ from maskMem]
    exact reads i
  have directionGrant : DataGrants [loadDirection] (runDecoded loadLanes masks) := by
    let lanes := runDecoded loadLanes masks
    have effect := load_lanes_effect masks
    have mode := effect.2.1 11#5 (by decide +kernel)
    refine ⟨?_, trivial⟩
    change ([Access.read (lanes.reg 11#5 + 0#64) .double]).all (Access.permitted lanes.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, show lanes.mem = _ from effect.2.2.1,
      show lanes.reg 11#5 = _ from mode, show masks.mem = _ from maskMem, show masks.reg 11#5 = _ from maskMode] using direction
  have arguments : DataGrants loadBitsliceArguments masks :=
    (data_grants_append _ _ _).mpr ⟨lanes_data masks false granted, directionGrant⟩
  have data : DataGrants (maskSetupCode ++ loadBitsliceArguments) entered :=
    (data_grants_append _ _ _).mpr ⟨DataGrants.no_memory _ _ (by decide +kernel), arguments⟩
  have read := fragment_observed bitslice_fragments_checked.2.1 pc code entry data
  rw [run_append] at read
  have front : CtrNativeRun base entered (observations (maskSetupCode ++ loadBitsliceArguments) entered) loaded := read
  obtain ⟨_, regs, _, loadedPC, _⟩ := load_bitslice_arguments_effect masks
  have beforeAxis : loaded.pc = address base (branchOffset true) := by
    rw [show loaded.pc = _ from loadedPC, show masks.pc = _ from cursor, pc, address_plus base 6 78, address_plus base 84 34]
    rfl
  obtain ⟨transposed, packedPC, middleSize⟩ :=
    transpose_native base loaded beforeAxis (front.keeps_code code) (front.keeps_exec entry)
  have beforeStore := front.append transposed
  have outside : OutsideTransposeRegisters 10#5 := by unfold OutsideTransposeRegisters; decide +kernel
  have constants : TransposeMasks loaded := load_bitslice_masks masks (mask_setup_values entered)
  have value := transform_bitslice_effect loaded constants
  have packedArg : packed.reg 10#5 = entered.reg 10#5 :=
    (value.2.1 _ outside).trans ((regs _ (by decide) outside.2).trans maskPtr)
  have output (i : Fin 8) : (Access.write (laneAddress packed i) .double).permitted packed.mem = true := by
    rw [laneAddress, packedArg]
    exact beforeStore.permitted_after _ (writes i)
  have finished := fragment_observed bitslice_fragments_checked.2.2.2.1
    (show packed.pc = address base 0x44a from packedPC) (beforeStore.keeps_code code) (beforeStore.keeps_exec entry)
    ((data_grants_append _ _ _).mpr ⟨lanes_data packed true output, ⟨rfl, trivial⟩⟩)
  have shape : executeBitsliceCore entered = runDecoded storeBitsliceResult packed := by
    simp only [executeBitsliceCore, packed, loaded, masks]
  rw [← shape] at finished
  refine ⟨beforeStore.append finished, ?_⟩
  have lengths : (maskSetupCode ++ loadBitsliceArguments).length + ((1 + byteTransposeCode.length) + bitTransposeCode.length +
      (1 + byteTransposeCode.length)) + storeBitsliceResult.length =
      bitsliceInstructions.length - leafEnterCode.length - leafLeaveCode.length := by decide +kernel
  simp only [bitsliceCoreEvents, List.length_append, observations_length]
  rw [← lengths]
  simp only [List.length_append]
  change _ + _ + (bitsliceTransformEvents loaded).length + _ ≤ _
  omega

set_option maxRecDepth 8192 in
theorem bitslice_native_observed (base : BitVec 64) (s : CPU) (pc : s.pc = CtrRoutine.bitslice.address base)
    (permissions : BitslicePermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (bitsliceEvents s) (executeBitslice s) ∧ (bitsliceEvents s).length ≤ bitsliceInstructions.length := by
  have start : s.pc = address base 0 := by simp only [address, pc, BitVec.add_zero]
  have began := fragment_observed bitslice_fragments_checked.1 start code entry (enter_data s permissions)
  have layout := leaf_enter_effect s
  unfold executeBitslice bitsliceEvents
  generalize runDecoded leafEnterCode s = entered at began layout ⊢
  obtain ⟨_, encPC, encSP, _, encPtr, encMode⟩ := layout
  have atMasks : entered.pc = address base 6 := by rw [encPC, pc]; rfl
  have reads (i : Fin 8) : (Access.read (laneAddress entered i) .double).permitted entered.mem = true := by
    rw [laneAddress, encPtr]
    exact began.permitted_after _ (permissions.dataRead i)
  have writes (i : Fin 8) : (Access.write (laneAddress entered i) .double).permitted entered.mem = true := by
    rw [laneAddress, encPtr]
    exact began.permitted_after _ (permissions.dataWrite i)
  obtain ⟨core, middleSize⟩ :=
    bitslice_core_native base entered atMasks reads
      (by rw [encMode]; exact began.permitted_after _ permissions.directionRead) writes (began.keeps_code code) (began.keeps_exec entry)
  let out := executeBitsliceCore entered
  have throughCore := began.append core
  obtain ⟨_, stack, _, finalPC, _⟩ := bitslice_core_effect entered
  have finalSP : out.reg 2#5 = leafStack s := stack.trans encSP
  have atReturn : out.pc = address base 0x46c := by
    rw [show out.pc = _ from finalPC, atMasks, address_plus base 6 1126]
  have frameData : DataGrants leafLeaveCode out := by
    apply leave_data
    · rw [finalSP]; exact throughCore.permitted_after _ (permissions.stackRead 0)
    · rw [finalSP]; exact throughCore.permitted_after _ (permissions.stackRead 1)
  have returned := fragment_observed bitslice_fragments_checked.2.2.2.2 atReturn
    (throughCore.keeps_code code) (throughCore.keeps_exec entry) frameData
  refine ⟨throughCore.append returned, ?_⟩
  simp only [List.length_append, observations_length]
  have fits : leafEnterCode.length + leafLeaveCode.length ≤ bitsliceInstructions.length := by decide +kernel
  omega

theorem bitslice_native (base : BitVec 64) (s : CPU) (pc : s.pc = CtrRoutine.bitslice.address base)
    (permissions : BitslicePermissions s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (executeBitslice s) ∧ events.length ≤ bitsliceInstructions.length :=
  ⟨bitsliceEvents s, bitslice_native_observed base s pc permissions code entry⟩

def bitslicePublicRegs : List Crypto.RISCV64.Reg := [0#5, 1#5, 2#5, 10#5, 11#5]

set_option maxRecDepth 8192 in
private theorem axis_public (before : Bool) {s t : CPU} (same : PublicFlow bitslicePublicRegs s t) :
    axisEvents before s = axisEvents before t ∧ PublicFlow bitslicePublicRegs (axisTranspose before s) (axisTranspose before t) := by
  obtain ⟨trace, flow⟩ := public_fragment (ops := [axisBranch before]) (selected := bitslicePublicRegs)
    (by cases before <;> decide +kernel) same
  simp only [runDecoded, List.foldl_cons, List.foldl_nil] at flow
  have choose : performsByteTranspose before s = performsByteTranspose before t := by
    have mode := same.regs 11#5 (by decide +kernel)
    cases before <;> simp [performsByteTranspose, mode]
  by_cases take : performsByteTranspose before t
  · have takeS := choose.mpr take
    simp only [axisEvents, axis_shape, if_pos take, if_pos takeS, trace]
    have bytes := public_fragment (ops := byteTransposeCode) (selected := bitslicePublicRegs)
      (by decide +kernel) flow
    exact ⟨congrArg (observations [axisBranch before] t ++ ·) bytes.1, bytes.2⟩
  · have skipS := fun h => take (choose.mp h)
    simp only [axisEvents, axis_shape, if_neg take, if_neg skipS, trace, List.append_nil]
    exact ⟨trivial, flow⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem bitslice_public_trace {s t : CPU} (same : PublicFlow bitslicePublicRegs s t)
    (direction :
      let a := runDecoded leafEnterCode s
      let b := runDecoded leafEnterCode t
      a.mem.read64 (a.reg 11#5) = b.mem.read64 (b.reg 11#5)) :
    bitsliceEvents s = bitsliceEvents t := by
  have front := public_fragment (ops := leafEnterCode) (selected := bitslicePublicRegs) (by decide +kernel) same
  let left := runDecoded leafEnterCode s
  let right := runDecoded leafEnterCode t
  let a := runDecoded maskSetupCode left
  let b := runDecoded maskSetupCode right
  have initial := public_fragment (ops := maskSetupCode ++ loadLanes) (selected := bitslicePublicRegs) (by decide +kernel) front.2
  have mode := public_step initial.2 loadDirection (by decide +kernel)
  have trace : observations (maskSetupCode ++ loadBitsliceArguments) left =
      observations (maskSetupCode ++ loadBitsliceArguments) right := by
    have shape : maskSetupCode ++ loadBitsliceArguments = (maskSetupCode ++ loadLanes) ++ [loadDirection] := by
      simp only [loadBitsliceArguments, List.append_assoc]
    rw [shape, observations_append (maskSetupCode ++ loadLanes) [loadDirection] left,
      observations_append (maskSetupCode ++ loadLanes) [loadDirection] right]
    exact congrArg₂ List.append initial.1 (congrArg (fun accesses => [accesses]) mode.1)
  have read : PublicFlow bitslicePublicRegs (runDecoded loadBitsliceArguments a) (runDecoded loadBitsliceArguments b) := by
    have samePC := mode.2.pc
    simp only [run_append] at samePC
    have leftMode := (load_bitslice_arguments_effect a).2.2.2.2
    have rightMode := (load_bitslice_arguments_effect b).2.2.2.2
    obtain ⟨memoryA, _, _, argA, _, _⟩ := mask_setup_frame left
    obtain ⟨memoryB, _, _, argB, _, _⟩ := mask_setup_frame right
    refine ⟨by simpa only [loadBitsliceArguments, run_append, run_direction, a, b, left, right] using samePC, ?_⟩
    intro reg member
    by_cases eq : reg = 11#5
    · subst reg
      rw [leftMode, rightMode, show a.mem = _ from memoryA, show b.mem = _ from memoryB,
        show a.reg 11#5 = _ from argA, show b.reg 11#5 = _ from argB]
      exact direction
    · have kept : reg ∈ publicAfter loadDirection bitslicePublicRegs := by
        change reg ∈ bitslicePublicRegs.filter (· != 11#5)
        exact List.mem_filter.mpr ⟨member, bne_iff_ne.mpr eq⟩
      have observed := mode.2.regs reg kept
      simpa only [run_append, loadBitsliceArguments, run_direction, a, b, left, right] using observed
  have first := axis_public true read
  have bits := public_fragment (ops := bitTransposeCode) (selected := bitslicePublicRegs) (by decide +kernel) first.2
  have last := axis_public false bits.2
  have output := public_fragment (ops := storeBitsliceResult) (selected := [0#5, 1#5, 2#5]) (by decide +kernel) last.2
  have next : PublicFlow [0#5, 1#5, 2#5] (executeBitsliceCore (runDecoded leafEnterCode s))
      (executeBitsliceCore (runDecoded leafEnterCode t)) := by
    simpa only [executeBitsliceCore, transformBitslice, axisTranspose, if_true, if_false, Bool.false_eq_true] using output.2
  have finish := public_fragment (ops := leafLeaveCode) (selected := []) (by decide +kernel) next
  apply congrArg₂ List.append _ finish.1
  apply congrArg₂ List.append front.1
  unfold bitsliceCoreEvents bitsliceTransformEvents
  refine congrArg₂ List.append ?_ ?_
  · apply congrArg₂ List.append trace
    exact congrArg₂ List.append (congrArg₂ List.append first.1 bits.1) last.1
  · simpa only [transformBitslice, axisTranspose, if_true, if_false, Bool.false_eq_true] using output.1

end Crypto.AES128CTR.RISCV64
