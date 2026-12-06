import Proofs.SHA512OneShot.RISCV64CallerCopySetupSail
import Proofs.SHA512OneShot.RISCV64TailCopyAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (Region)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Digest (messageBlocks_length tailCount)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace forwardEven)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (logical_read_one logical_write_one)

abbrev Invocation.tail {base : Addr} (call : Invocation base) := call.message.bytes.size % 128

private theorem offsetRAM {p : Addr} {n : Nat} (ready : RAMWindow p n) (off size : Nat)
    (fit : off + size ≤ n) : RAMWindow (p + BitVec.ofNat 64 off) size := by
  have h := ready.2
  have pos : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [RAMWindow, pos]
  exact ⟨Nat.le_trans ready.1 (Nat.le_add_right _ _), by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem callerTailCopyMemory {base : Addr} (call : Invocation base) :
    TailCopyMemory (base + 176#64) call.copyEntry call.tail := by
  let s := call.view
  let data := call.updateBlockSite
  let start := call.copyEntry
  let n := call.blocks.length
  let tail := call.tail
  let root := call.memory.frame.base
  let input := call.memory.input.base
  let off := call.message.offset
  let buf := regionSlice call.memory.frame 936 tail
  have count := updateFromCaller call
  have view := wrapperUpdateEntry_view s (callerInit call)
  have prefixView := emptyUpdate_effect call.updateEntered _ count.abi.empty count.descriptor.count
  have reset := runUpdateBlocks_control data call.blocks (callerBlockCount call) (updateCompressor_fromCaller call)
  have args := tailCopySetup_effect call.afterFullBlocks
  have mask : (data.reg 18#5).toNat % 128 = tail := by
    rw [show data.reg 18#5 = _ from prefixView.bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.caller.memory.countFits]
  have countReg : start.reg 6#5 = BitVec.ofNat 64 tail := by
    rw [show start.reg 6#5 = _ from args.bytes, show call.afterFullBlocks.reg 18#5 = _ from reset.length]
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, mask, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt call.message.bytes.size (by decide : 0 < 128); omega)).symm
  have dst : start.reg 7#5 = root + 936#64 := by
    rw [show start.reg 7#5 = _ from args.destination, show call.afterFullBlocks.reg 8#5 = _ from reset.context,
      show data.reg 8#5 = _ from prefixView.context, show call.updateEntered.reg 10#5 = _ from view.ctx]
    change s.reg 2#5 - 320#64 + 72#64 = s.reg 2#5 - 1184#64 + 936#64
    rw [show 1184#64 = 320#64 + 864#64 from rfl, ← BitVec.sub_sub,
      show 936#64 = 864#64 + 72#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have source : start.reg 9#5 = input + BitVec.ofNat 64 (off + 128 * n) := by
    rw [show start.reg 9#5 = _ from args.source, show call.afterFullBlocks.reg 9#5 = _ from reset.stream,
      show data.reg 9#5 = _ from prefixView.source, seedUpdateInput, count.descriptor.offset,
      view.src, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have beforePC := callerAfterFullBlocks_pc call
  have pc : start.pc = base + 176#64 + 154#64 := by
    rw [show start.pc = _ from args.cursor, beforePC, BitVec.add_assoc]
    rfl
  have even : start.pc.toNat % 2 = 0 := by
    have aligned := call.caller.imageAligned
    rw [pc]
    exact forwardEven _ 154 (forwardEven _ 176 (by omega) (by decide)) (by decide)
  have apart : ∀ i < tail, tail ≤ (start.reg 9#5 + BitVec.ofNat 64 i - start.reg 7#5).toNat := by
    intro i fit
    rw [show start.reg 9#5 = _ from args.source, show start.reg 7#5 = _ from args.destination,
      show call.afterFullBlocks.reg 9#5 = _ from reset.stream, show call.afterFullBlocks.reg 8#5 = _ from reset.context,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have apart : ∀ i < (data.reg 18#5).toNat % 128, (data.reg 18#5).toNat % 128 ≤
        (data.reg 9#5 + BitVec.ofNat 64 (128 * n + i) - (data.reg 8#5 + 72#64)).toNat := count.abi.copyApart
    rw [mask] at apart
    exact apart i fit
  have tailBound : tail < 128 := Nat.mod_lt _ (by decide)
  have split : 128 * n + tail = call.message.bytes.size := by
    dsimp only [n]
    rw [messageBlocks_length]
    exact Nat.div_add_mod _ _
  have reach : off + 128 * n + tail ≤ call.memory.input.bytes := by
    have used : off + call.message.bytes.size ≤ call.memory.input.bytes := call.caller.memory.usedExtent
    omega
  have onboard := call.spanRAM call.memory.input call.caller.memory.inputValid (by
    have used : call.message.offset + call.message.bytes.size ≤ call.memory.input.bytes := call.caller.memory.usedExtent
    have start := call.caller.memory.layout.1
    omega) (fun p h => .inl (.inl h))
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  obtain ⟨_, path⟩ := callerCopySetup_trace call
  have text := (call.codeSlice Crypto.SHA512SeedImage.RISCV64.update 176 208 (by decide) (by decide)
    (by decide +kernel) call.caller.code.updateCode).native path
  refine ⟨text, pc, even, Nat.le_of_lt tailBound, countReg, apart, ?_, ?_, ?_, ?_⟩
  · rw [source]
    exact offsetRAM onboard _ _ reach
  · rw [dst]
    exact offsetRAM frameRAM 936 tail (by change 936 + tail ≤ 1184; omega)
  · intro j hj
    apply path.keepsRead _ 1
    apply logical_read_one call.caller.memory
    apply Or.inr
    apply Or.inl
    have valid := caller_region_contains_offset _ call.caller.memory.payload_valid (128 * n + j) (by
      change 128 * n + j < call.message.bytes.size
      omega)
    change (call.memory.payload call.message).Contains (input + BitVec.ofNat 64 off + BitVec.ofNat 64 (128 * n + j)) at valid
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc] at valid
  · intro j hj
    have w (p : Addr) : start.mem.canWrite p 1 = s.mem.canWrite p 1 :=
      allPerm_eq_of_perm path.permissions _ _ _
    rw [w, dst, BitVec.add_assoc, ← show BitVec.ofNat 64 936 = 936#64 from rfl, ← BitVec.ofNat_add]
    exact logical_write_one call.caller.memory (.inr (caller_region_contains_offset _ call.caller.memory.frameValid _
      (by change 936 + j < 1184; omega)))

def callerTailCopyPlacement {base : Addr} (call : Invocation base) :=
  tailCopy_fromMemory (callerTailCopyMemory call)

end Crypto.SHA512OneShot.RISCV64
