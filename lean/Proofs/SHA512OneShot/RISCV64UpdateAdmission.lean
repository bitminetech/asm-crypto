import Proofs.SHA512OneShot.RISCV64Caller
import Proofs.SHA512OneShot.RISCV64WrapperInit
import Proofs.SHA512OneShot.FrameOffsets

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (caller_enter_execution callerEnter execute savedBase reservedStack)
open Crypto.SHA512Block.RISCV64 (SeedInitInput seedInitCall_result seedWrapperEntered seedWrapperInitEntry
  seedWrapperInitReturn seedWrapperUpdateEntry seedUpdateEntered seedWrapperContext seedWrapperDescriptor
  seedWrapperInit_effect seedWrapperInit_pc seedWrapperUpdate_effect wrapperUpdateEntry_view enter_stack wordOffset)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_byte)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Reference (sha512InitialWord)
open Crypto.SHA512.RISCV64 (pool buffer)
open Crypto.Keccak256 (CallMemory)

private theorem ownFrameOffsets (s : CPU) :
    savedBase s = (s.reg 2#5 - 1184#64) + BitVec.ofNat 64 1072 ∧
    seedWrapperContext s = (s.reg 2#5 - 1184#64) + BitVec.ofNat 64 864 ∧
    seedWrapperContext s - 112#64 = (s.reg 2#5 - 1184#64) + BitVec.ofNat 64 752 := by
  have fixed (n : Nat) (sum : (1184#64 : Addr) = BitVec.ofNat 64 n + BitVec.ofNat 64 (1184 - n)) :
      s.reg 2#5 - BitVec.ofNat 64 n = s.reg 2#5 - 1184#64 + BitVec.ofNat 64 (1184 - n) := by
    calc
      _ = (s.reg 2#5 - (BitVec.ofNat 64 n + BitVec.ofNat 64 (1184 - n))) + BitVec.ofNat 64 (1184 - n) := by
        rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
      _ = _ := by rw [← sum]
  exact ⟨fixed 112 (by decide +kernel), fixed 320 (by decide +kernel), by
    change (s.reg 2#5 - 320#64) - 112#64 = _
    rw [BitVec.sub_sub]
    exact fixed 432 (by decide +kernel)⟩

private theorem enter_outside (s : CPU) (locals : Nat) (p : Addr) (apart : 104 ≤ (p - savedBase s).toNat) :
    (execute (callerEnter locals) s).mem.cells p = s.mem.cells p := by
  rw [(caller_enter_execution s locals).2.2]
  exact writeWords_outside _ _ _ 13 p apart

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem wrapperUpdate_outside (s : CPU)
    (init : SeedInitInput (seedWrapperInitEntry s)) (p : Addr)
    (outside : 1184 ≤ (p - (s.reg 2#5 - 1184#64)).toNat) :
    (seedUpdateEntered (seedWrapperUpdateEntry s)).mem.cells p = s.mem.cells p := by
  have offsets := ownFrameOffsets s
  have caller : 104 ≤ (p - savedBase s).toNat := by
    rw [offsets.1]
    exact frameOffset p _ 1072 1184 104 (by decide) (by decide) outside
  have inner : 72 ≤ (p - seedWrapperContext s).toNat := by
    rw [offsets.2.1]
    exact frameOffset p _ 864 1184 72 (by decide) (by decide) outside
  have sub : 104 ≤ (p - (seedWrapperContext s - 112#64)).toNat := by
    rw [offsets.2.2]
    exact frameOffset p _ 752 1184 104 (by decide) (by decide) outside
  have passed := seedWrapperInit_effect (seedWrapperEntered s)
  have initialized := seedInitCall_result (seedWrapperInitEntry s) init
  have args := seedWrapperUpdate_effect (seedWrapperInitReturn s)
  have callerSP : (seedWrapperInitReturn s).reg 2#5 = seedWrapperContext s :=
    (initialized.kept 2#5 (by decide) (by decide)).trans (passed.1.sp.trans (enter_stack s 208))
  have initContext : (seedWrapperInitEntry s).reg 10#5 = seedWrapperContext s :=
    passed.1.ctx.trans (enter_stack s 208)
  have updateBase : savedBase (seedWrapperUpdateEntry s) = seedWrapperContext s - 112#64 := by
    rw [savedBase, show (seedWrapperUpdateEntry s).reg 2#5 = _ from args.1.sp, callerSP]
  have keptUpdate := enter_outside (seedWrapperUpdateEntry s) 0 p (by rw [updateBase]; exact sub)
  have keptInit : (seedWrapperInitReturn s).mem.cells p = (seedWrapperInitEntry s).mem.cells p := by
    unfold seedWrapperInitReturn
    exact initialized.outside p (by rw [initContext]; exact inner)
  unfold seedUpdateEntered
  rw [keptUpdate,
    show (seedWrapperUpdateEntry s).mem = _ from args.1.mem, keptInit,
    show (seedWrapperInitEntry s).mem = _ from passed.1.mem]
  exact enter_outside s 208 p caller

theorem wrapperUpdate_encoded {base : Addr} (call : Invocation base)
    (init : SeedInitInput (seedWrapperInitEntry call.view)) :
    let entered := seedUpdateEntered (seedWrapperUpdateEntry call.view)
    EncodedByteList entered.mem (entered.reg 11#5) call.message := by
  let entered := seedUpdateEntered (seedWrapperUpdateEntry call.view)
  have geometry := wrapperUpdateEntry_view call.view init
  change EncodedByteList entered.mem (entered.reg 11#5) call.message
  rw [show entered.reg 11#5 = call.view.reg 10#5 from geometry.src]
  refine call.encoded.preserved call.caller.memory.layout call.caller.memory.extent call.caller.memory.inputValid ?_
  intro p inside
  exact wrapperUpdate_outside call.view init p (call.caller.memory.frame_outside (.inl inside))

private theorem exactIVByte (i j : Fin 8) :
    (sha512InitialWord i).extractLsb' (8 * j.val) 8 = Crypto.SHA512.RISCV64IV[8 * i.val + j.val]!.toBitVec := by
  revert i j
  decide +kernel

theorem callerIVByte {base : Addr} (call : Invocation base) (k : Fin 64) :
    call.cpu.mem.read8 (base + 2880#64 + BitVec.ofNat 64 k.val) =
      Crypto.SHA512.RISCV64IV[k.val]!.toBitVec := by
  let i : Fin 8 := ⟨k.val / 8, by have := k.isLt; omega⟩
  let j : Fin 8 := ⟨k.val % 8, Nat.mod_lt _ (by decide)⟩
  have pos : 8 * i.val + j.val = k.val := by
    change 8 * (k.val / 8) + k.val % 8 = k.val
    omega
  have address : base + 2880#64 + wordOffset i.val + BitVec.ofNat 64 j.val =
      base + 2880#64 + BitVec.ofNat 64 k.val := by
    unfold wordOffset
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, pos]
  rw [← address, ← read64_byte, call.caller.code.initial i, exactIVByte, pos]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem callerInit {base : Addr} (call : Invocation base) :
    SeedInitInput (seedWrapperInitEntry call.view) := by
  let s := call.view
  let entry := seedWrapperInitEntry s
  have pc : s.pc = base := call.caller.pc
  have frame := ownFrameOffsets s
  have passed := seedWrapperInit_effect (seedWrapperEntered s)
  have atPool : pool entry = base + 2880#64 := by
    unfold pool entry
    rw [seedWrapperInit_pc, pc, BitVec.add_assoc]
    rfl
  have atBuffer : buffer entry = seedWrapperContext s := passed.1.ctx.trans (enter_stack s 208)
  have atLink : entry.reg 1#5 = base + 38#64 := by
    change (execute _ (seedWrapperEntered s)).reg 1#5 = _
    rw [passed.1.ra, show (seedWrapperEntered s).pc = s.pc + 28#64 from (caller_enter_execution s 208).2.1,
      pc, BitVec.add_assoc]
    rfl
  have inImage (i : Nat) (extent : i < 64) :
      (callMemory base call.cpu call.extent).image.Contains (base + 2880#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2880 = 2880#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.caller.memory.imageValid _ (by change 2880 + i < 2944; omega)
  have outside (i : Nat) (extent : i < 64) :
      1184 ≤ (base + 2880#64 + BitVec.ofNat 64 i - (s.reg 2#5 - 1184#64)).toNat :=
    call.caller.memory.frame_outside (.inr (.inr (inImage i extent)))
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro i fits j
    rw [atPool, atBuffer, frame.2.1, BitVec.add_assoc (base + 2880#64), ← BitVec.ofNat_add]
    exact frameOffset _ _ 864 1184 72 (by decide) (by decide)
      (outside (8 * i + j.val) (by have := j.isLt; omega))
  · intro k
    let p := base + 2880#64 + BitVec.ofNat 64 k.val
    have spill : 104 ≤ (p - savedBase s).toNat := by
      rw [frame.1]
      exact frameOffset _ _ 1072 1184 104 (by decide) (by decide) (outside _ k.isLt)
    have bytes : entry.mem.read8 p = call.cpu.mem.read8 p := by
      rw [show entry.mem = (seedWrapperEntered s).mem from passed.1.mem]
      have unchanged := read8_of_cell _ (enter_outside s 208 p spill)
      exact unchanged
    rw [atPool]
    exact bytes.trans (callerIVByte call k)
  · rw [atLink, BitVec.toNat_add]
    have aligned := call.caller.imageAligned
    change (base.toNat + 38) % 2^64 % 2 = 0
    omega

end Crypto.SHA512OneShot.RISCV64
