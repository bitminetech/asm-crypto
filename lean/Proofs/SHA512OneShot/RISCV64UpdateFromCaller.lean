import Proofs.SHA512OneShot.RISCV64UpdateCompressorAdmission
import Proofs.SHA512OneShot.RISCV64UpdateReference

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute caller_enter_execution savedBase reservedStack)
open Crypto.SHA512Block.RISCV64 (SeedInitInput seedInitCall_result seedWrapperInitEntry seedWrapperInitReturn
  seedWrapperUpdateEntry seedWrapperInit_effect seedWrapperUpdate_effect seedWrapperEntered
  seedWrapperContext seedUpdateEntered seedUpdateBeforeBlocks seedUpdateInput contextCount contextBuffer localBase
  outsideFrame seedUpdateCheckBlocks wrapperUpdateEntry_view wordOffset)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)

private theorem framePoint (base : Addr) (part region : Nat) (width : Nat) (has : region + width ≤ part)
    (fit : part < 2^64) : width ≤ (base + BitVec.ofNat 64 part - (base + BitVec.ofNat 64 region)).toNat := by
  have H : base + BitVec.ofNat 64 part - (base + BitVec.ofNat 64 region) = BitVec.ofNat 64 (part - region) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [← BitVec.add_assoc (BitVec.ofNat 64 (part - region)), BitVec.add_comm (BitVec.ofNat 64 (part - region)) base,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega : region ≤ part)]
  rw [H, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem belowContext (base : Addr) (p : Nat) (below : p < 864) :
    128 ≤ (base + BitVec.ofNat 64 p - (base + 864#64)).toNat ∧
      128 ≤ (base + BitVec.ofNat 64 p - (base + 928#64)).toNat ∧
      128 ≤ (base + BitVec.ofNat 64 p - (base + 936#64)).toNat := by
  have point (r : Nat) (k : r ≤ 936) (above : p < r) :
      128 ≤ (base + BitVec.ofNat 64 p - (base + BitVec.ofNat 64 r)).toNat := by
    rw [← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : r < 2^64), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2^64)]
    exact (by omega : 128 ≤ 2^64 - r + p).trans_eq (Nat.mod_eq_of_lt (by omega : 2^64 - r + p < 2^64)).symm
  exact ⟨point 864 (by decide) below, point 928 (by decide) (by omega), point 936 (by decide) (by omega)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem updateFromCaller {base : Addr} (call : Invocation base) :
    UpdateReferenceInput (seedWrapperUpdateEntry call.view) call.message := by
  let s := call.view
  let root := s.reg 2#5 - 1184#64
  let update := seedWrapperUpdateEntry s
  let entry := seedUpdateEntered update
  let data := seedUpdateBeforeBlocks entry
  let launch := fullCall data
  let count := BitVec.ofNat 64 call.message.bytes.size
  let blocks := messageBlocks call.message.bytes.data
  let n := call.message.bytes.size / 128
  let tail := call.message.bytes.size % 128
  have i := callerInit call
  have encoding := wrapperUpdate_encoded call i
  have zero := (wrapperUpdate_initial s i).1
  have entered := wrapperUpdateEntry_view s i
  have front := emptyUpdate_effect entry count zero encoding.count
  have gate := fullBlockGate_effect data
  have next := updateFullCall_effect (execute seedUpdateCheckBlocks data)
  have abiLength : (data.reg 18#5).toNat % 128 = tail := by
    rw [show data.reg 18#5 = count from front.bytes, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt call.caller.memory.countFits]
  have length : blocks.length = n := messageBlocks_length call.message.bytes.data
  have incomingStack : data.reg 2#5 = seedWrapperContext s - 112#64 := front.stack.trans entered.sp
  have layout : localBase launch = root := by
    rw [localBase, reservedStack, show launch.reg 2#5 = _ from next.stack,
      show (execute seedUpdateCheckBlocks data).reg 2#5 = _ from gate.stack, incomingStack]
    change s.reg 2#5 - 320#64 - 112#64 - 752#64 = root
    simp [root, BitVec.sub_sub]
  have stackSave : savedBase update = root + BitVec.ofNat 64 752 := by
    have h : entry.reg 2#5 = savedBase update := by
      exact updateEntered_stack update
    rw [← h, show entry.reg 2#5 = _ from entered.sp]
    change s.reg 2#5 - 320#64 - 112#64 = s.reg 2#5 - 1184#64 + 752#64
    rw [BitVec.sub_sub, show 320#64 + 112#64 = 432#64 from rfl, show 1184#64 = 432#64 + 752#64 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have ctx : entry.reg 10#5 = root + BitVec.ofNat 64 864 := by
    rw [show entry.reg 10#5 = _ from entered.ctx]
    change s.reg 2#5 - 320#64 = s.reg 2#5 - 1184#64 + 864#64
    rw [show 1184#64 = 320#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have countAddr : contextCount entry = root + BitVec.ofNat 64 928 := by
    rw [contextCount, ctx, BitVec.add_assoc]
    rfl
  have dataCtx : data.reg 8#5 = root + BitVec.ofNat 64 864 := front.context.trans ctx
  have buffer : data.reg 8#5 + 72#64 = root + BitVec.ofNat 64 936 := by
    rw [dataCtx, BitVec.add_assoc]
    rfl
  have payload : seedUpdateInput entry = s.reg 10#5 + BitVec.ofNat 64 call.message.offset := by
    rw [seedUpdateInput, encoding.offset, show entry.reg 11#5 = _ from entered.src]
    rfl
  have tailPast (j : Nat) (fits : j < tail) :
      1184 ≤ (seedUpdateInput entry + BitVec.ofNat 64 (128 * n + j) - root).toNat := by
    have index : 128 * n + j < call.message.bytes.size := by
      have eq := Nat.mod_add_div call.message.bytes.size 128
      dsimp only [n, tail] at fits ⊢
      omega
    apply call.caller.memory.frame_outside
    apply Or.inl
    apply call.caller.memory.payload_inside
    rw [payload]
    exact caller_region_contains_offset _ call.caller.memory.payload_valid _ index
  have link : update.reg 1#5 = base + 46#64 := by
    have start := seedWrapperInit_effect (seedWrapperEntered s)
    have initialized := seedInitCall_result (seedWrapperInitEntry s) i
    have passed := seedWrapperUpdate_effect (seedWrapperInitReturn s)
    rw [show update.reg 1#5 = _ from passed.1.ra,
      show (seedWrapperInitReturn s).pc = _ from initialized.returns,
      show (seedWrapperInitEntry s).reg 1#5 = _ from start.1.ra,
      (show (seedWrapperEntered s).pc = s.pc + 28#64 from (caller_enter_execution s 208).2.1),
      show s.pc = base from call.caller.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have retEven : (update.reg 1#5).toNat % 2 = 0 := by
    rw [link, BitVec.toNat_add]
    have aligned := call.caller.imageAligned
    change (base.toNat + 46) % 2^64 % 2 = 0
    omega
  refine ⟨call.caller.memory.layout, call.caller.memory.countFits, encoding,
    ⟨zero, updateCompressor_fromCaller call, ?_, ?_, retEven⟩, ?_, ?_⟩
  · intro k j
    let off := 752 + 8 * k.val + j.val
    have small : off < 864 := by have := k.isLt; have := j.isLt; omega
    have moved := belowContext root off small
    have address : savedBase update + wordOffset k.val + BitVec.ofNat 64 j.val = root + BitVec.ofNat 64 off := by
      rw [stackSave, wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      simp [off, Nat.add_assoc]
    dsimp only
    rw [address, outsideFrame, layout, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      abiLength, buffer, dataCtx, countAddr]
    exact ⟨fun _ => by dsimp [off]; omega, (by decide : 64 ≤ 128).trans moved.1,
      (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 128))).trans moved.2.2, (by decide : 8 ≤ 128).trans moved.2.1⟩
  · dsimp only
    rw [abiLength, show data.reg 9#5 = _ from front.source, buffer, length]
    intro j bound
    exact frameOffset _ _ 936 1184 tail (by decide)
      (by have := Nat.mod_lt call.message.bytes.size (by decide : 0 < 128); dsimp [tail]; omega)
      (tailPast j bound)
  · intro j _
    rw [outsideFrame, layout, countAddr, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  · intro j bound
    dsimp only
    have away := tailPast j bound
    rw [outsideFrame, layout, ctx, countAddr]
    exact ⟨fun _ => (by decide : 752 ≤ 1184).trans away, frameOffset _ _ 864 1184 64 (by decide) (by decide) away,
      frameOffset _ _ 928 1184 8 (by decide) (by decide) away⟩

end Crypto.SHA512OneShot.RISCV64
