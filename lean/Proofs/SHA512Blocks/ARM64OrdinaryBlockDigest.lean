import Proofs.SHA512Blocks.ARM64OrdinaryBlockBorrow
import Proofs.SHA512Blocks.ARM64OrdinaryUpdateDigest
import Proofs.SHA512Blocks.ARM64UpdateReference

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word initial compress)
open Crypto.Reference.SHA512Digest (stateWords_injective messageBlocks)
open Crypto.SHA512Block.ARM64 (inputHash hashAddress)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (enter_code enteredState frameMem read64_eq_of_cells writeWords_outside)

private theorem readHashWord (s : Arm64.State) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

theorem countSize {base : Word} (call : Invocation base) :
    (rootBlockCount call).toNat = call.message.bytes.size / 128 := by
  unfold rootBlockCount
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := call.caller.memory.countFits; omega)]

private theorem writeKeepsWord (m : Arm64.Memory) (a value q : Word)
    (outside : ∀ j : Fin 8, 8 ≤ (q + BitVec.ofNat 64 j.val - a).toNat) :
    (m.write64 a value).read64 q = m.read64 q := by
  apply read64_eq_of_cells
  intro j
  exact write64_cells_outside _ _ _ _ (outside j)

private theorem frameKeepsContext (up : Arm64.State) (i : Fin 8) :
    (frameMem up 112#64).read64 (up.sp + BitVec.ofNat 64 (8 * i.val)) =
      up.mem.read64 (up.sp + BitVec.ofNat 64 (8 * i.val)) := by
  unfold frameMem
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  have shifted (p n m : Word) : p + n + m - (p - 112#64) = 112#64 + (n+m) := by bv_omega
  rw [shifted, ← show BitVec.ofNat 64 112 = 112#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
  omega

private theorem writtenCountKeepsHash {base : Word} (call : Invocation base)
    (t : Arm64.State) (site : fullAddresses t = rootBlockAddresses call) (i : Fin 8) :
    (countStored t).read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
      t.mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) := by
  have address : (fullAddresses t).count = call.view.sp - 320#64 := by
    rw [site]
    change call.view.sp - 1056#64 + 736#64 = _
    bv_omega
  unfold countStored
  rw [address]
  apply writeKeepsWord
  intro j
  have shifted (sp n m : Word) : sp - 304#64 + n + m - (sp - 320#64) = 16#64 + (n+m) := by bv_omega
  rw [shifted, ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
  omega

set_option maxRecDepth 8192 in
theorem gateHash {base : Word} (call : Invocation base) (i : Fin 8) :
    call.updateGateState.mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
      initial.words.get i := by
  let s := call.view
  let up := updateEntry s
  let t := call.updateGateState
  let p := s.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)
  have front := ordinaryUpdateFront call
  have stage := ordinaryUpdateStage call
  have entered : updatePushed up = enteredState up 112#64 :=
    enter_code up _ front.grants.aligned front.grants.bottom front.grants.save
  have programmed := Crypto.SHA512OneShot.ARM64.updateFront_effect_at (updatePushed up) _ front.grants.front 88#64
  have gate := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (updateFront up) 28#64
  have location := congrArg (fun sp : Word => sp + BitVec.ofNat 64 (8 * i.val)) stage.stack
  have savedWord : (updatePushed up).mem.read64 p = up.mem.read64 p := by
    let read := fun a : Word => (updatePushed up).mem.read64 a
    have memory : (updatePushed up).mem = frameMem up 112#64 := congrArg Arm64.State.mem entered
    exact (congrArg read location.symm).trans ((congrArg (fun m : Arm64.Memory => m.read64 _) memory).trans
      ((frameKeepsContext up i).trans (congrArg (fun a : Word => up.mem.read64 a) location)))
  have memory : t.mem = (updatePushed up).mem.write64 (s.sp - 304#64 + 64#64)
      (BitVec.ofNat 64 call.message.bytes.size) := gate.memory.trans
      ((show (updateFront up).mem = _ from programmed.memory).trans
        (congrArg (fun q : Word => (updatePushed up).mem.write64 (q + 64#64) _) front.context))
  have kept : ((updatePushed up).mem.write64 (s.sp - 304#64 + 64#64)
      (BitVec.ofNat 64 call.message.bytes.size)).read64 p = (updatePushed up).mem.read64 p := by
    apply writeKeepsWord
    intro j
    have shifted (sp n m : Word) : sp - 304#64 + n + m - (sp - 304#64 + 64#64) = n + m - 64#64 := by bv_omega
    change 8 ≤ (s.sp - 304#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      (s.sp - 304#64 + 64#64)).toNat
    rw [shifted, ← BitVec.ofNat_add, ← show BitVec.ofNat 64 64 = 64#64 from rfl, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
    have := i.isLt
    have := j.isLt
    omega
  exact (congrArg (fun m : Arm64.Memory => m.read64 p) memory).trans
    (kept.trans (savedWord.trans (ordinaryUpdateDigest call i)))

set_option maxRecDepth 8192 in
private theorem capturedMessage {base : Word} (call : Invocation base)
    (i : Fin (128 * (call.updateGateState.readReg64 .x2).toNat)) :
    (countStored call.updateGateState).read8
      ((fullAddresses call.updateGateState).data + BitVec.ofNat 64 i.val) = call.message.bytes.data[i.val]!.toBitVec := by
  let t := call.updateGateState
  have stage := ordinaryBlockSite call
  let data := call.memory.payload call.message
  have fits : i.val < call.message.bytes.size := by
    have size := i.isLt
    change i.val < 128 * (t.readReg64 .x2).toNat at size
    have amount := (congrArg BitVec.toNat stage.count).trans (countSize call)
    have premise : i.val < 128 * (call.message.bytes.size / 128) :=
      (congrArg (fun n : Nat => i.val < 128 * n) amount).mp size
    have blocks := Nat.div_mul_le_self call.message.bytes.size 128
    omega
  have address : (fullAddresses t).data = data.base := congrArg Addresses.data stage.addresses
  let p := data.base + BitVec.ofNat 64 i.val
  have payload : data.Contains p := caller_region_contains_offset _ call.caller.memory.payload_valid _ fits
  have inside := call.caller.memory.payload_inside payload
  have away : ¬call.memory.frame.Contains p := fun hit => call.caller.memory.frameInput p ⟨hit, inside⟩
  have counter := (rootBlockGeometry call).countValid
  have outsideCount : ¬(rootBlockAddresses call).countRegion.Contains p := fun hit =>
    away (Crypto.HMACSHA256.regionSlice_inside call.memory.frame 736 8 call.caller.memory.frameValid
      (by change 736 + 8 ≤ 1056; decide) p hit)
  have keptCount : (countStored t).cells p = t.mem.cells p := by
    apply write64_cells_outside
    rw [show fullAddresses t = _ from stage.addresses]
    exact caller_outside_delta _ counter p outsideCount
  obtain ⟨_, native⟩ := stage.reached
  have kept := native.frame_outside_exclusive call.scoped p (by
    rintro (out | frame)
    · exact call.caller.memory.digestInput p ⟨out, inside⟩
    · exact away frame)
  have bytes := call.encoded.bytes ⟨i.val, fits⟩
  rw [show (fullAddresses t).data = _ from address]
  exact (read8_of_cell p (keptCount.trans kept)).trans (by
    rw [getElem!_pos _ i.val fits]
    have placed : p = call.view.readReg64 .x0 + BitVec.ofNat 64 (call.message.offset + i.val) := by
      change call.view.readReg64 .x0 + BitVec.ofNat 64 call.message.offset + BitVec.ofNat 64 i.val = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [placed]
    simpa only [getElem!_pos call.message.bytes i.val fits, ByteArray.getElem_eq_getElem_data] using bytes)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ordinaryFullBlocks_reference {base : Word} (call : Invocation base)
    (present : rootBlockCount call ≠ 0#64) :
    let t := call.updateGateState
    let result := returned (fullEntry t) (t.readReg64 .x2).toNat
    ∀ i : Fin 8, result.mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
      ((messageBlocks call.message.bytes.data).foldl (fun h block => compress block h) initial).words.get i := by
  dsimp only
  let t := call.updateGateState
  have site := ordinaryBlockSite call
  have up := ordinaryUpdateStage call
  have front := ordinaryUpdateFront call
  have grants := ordinaryDispatchGrants call
  obtain ⟨_, pc, count, live⟩ := updatePrelude_replays (updateEntry call.view) front.grants up.pc up.text up.running
  have nonempty : BitVec.ofNat 64 call.message.bytes.size >>> 7 ≠ 0#64 :=
    fun h => present (site.count.symm.trans (count.trans h))
  have target := pc.trans (congrArg ((base + 160#64) + ·) (if_neg nonempty))
  have effect := direct_effect t target grants.aligned grants.write
  have hash : (fullAddresses t).hash = call.view.sp - 304#64 := by
    have address := congrArg Addresses.hash site.addresses
    exact address.trans (frameAddress call.view 304 (by decide)).symm
  have iv : inputHash (fullEntry t) = initial := by
    apply stateWords_injective
    apply Vector.ext
    intro i fit
    let k : Fin 8 := ⟨i, fit⟩
    change (inputHash (fullEntry t)).words.get k = initial.words.get k
    rw [readHashWord, show hashAddress (fullEntry t) = (fullAddresses t).hash from effect.context,
      hash, show (fullEntry t).mem = countStored t from effect.memory]
    exact (writtenCountKeepsHash call t site.addresses k).trans (gateHash call k)
  have countSize' : (t.readReg64 .x2).toNat = call.message.bytes.data.size / 128 :=
    (congrArg BitVec.toNat site.count).trans (countSize call)
  intro i
  have native := fullUpdate_reference t call.message.bytes.data target live grants.aligned grants.write countSize'
    grants.borrow (capturedMessage call) iv i
  rw [hash] at native
  exact native

end Crypto.SHA512Blocks.ARM64.Caller
