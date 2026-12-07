import Proofs.SHA512Blocks.RISCV64OrdinaryTailCopy
import Proofs.SHA512OneShot.RISCV64UpdateControl

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength logical_read_one logical_write_one)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedPhase BorrowedSailTrace forwardEven segmentFromLoadedText)
open Crypto.SHA512OneShot.RISCV64 (tailCopySetup_effect)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

def tailLength {base : Addr} (c : Invocation base) := c.message.bytes.size % 128

set_option maxRecDepth 8192 in
theorem ordinaryAfterBlocks_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (afterBlocks (updateEntry c.view)) := by
  let s := updateEntry c.view
  by_cases empty : fullCount s = 0#64
  · change BorrowedPhase c.memory.scope.protected c.view (afterBlocks s)
    rw [afterBlocks, if_pos empty]
    exact ordinaryUpdateGate_borrowed c
  · obtain ⟨events, front⟩ := ordinaryBlockDispatch_borrowed c empty
    have rights := c.scoped.preserved front.permissions
    have call := ordinaryBlockSubcall c empty
    obtain ⟨tail, replay, _, _⟩ := call.publicTrace call rights rights ⟨rfl, fun _ _ => rfl⟩
    change BorrowedPhase c.memory.scope.protected c.view (afterBlocks s)
    rw [afterBlocks, if_neg empty]
    exact ⟨events ++ tail, front.append replay⟩

private theorem maskTail (n : Nat) (fits : n < 2^64) :
    BitVec.ofNat 64 n &&& 127#64 = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
    show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt n (by decide : 0 < 128); omega)).symm

structure OrdinaryTailSetup {base : Addr} (c : Invocation base) where
  args : SegmentAccess seedUpdateCopySetupImage seedUpdateCopySetup (afterBlocks (updateEntry c.view))
    (tailStart (afterBlocks (updateEntry c.view)))
  memory : TailCopyMemory (base + 176#64) (tailStart (afterBlocks (updateEntry c.view))) (tailLength c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def ordinaryTailSetup {base : Addr} (c : Invocation base) : OrdinaryTailSetup c := by
  let before := afterBlocks (updateEntry c.view)
  let start := tailStart before
  let n := tailLength c
  let payload := c.memory.payload c.message
  let off := 128 * (c.message.bytes.size / 128)
  let root := c.memory.frame
  let dst := regionSlice root 936 n
  let src := regionSlice payload off n
  have shape := ordinaryTailEntry c
  obtain ⟨_, replay⟩ :=
    (Classical.choice (show Nonempty {ev : List (List Crypto.RISCV64.Access) //
      BorrowedSailTrace c.memory.scope.protected c.view ev before} from by
        obtain ⟨ev, path⟩ := ordinaryAfterBlocks_borrowed c
        exact ⟨⟨ev, path⟩⟩))
  have text := (c.codeSlice update 176 (byteLength update + 2) (by decide +kernel) (by decide +kernel)
    (by omega) c.caller.code.updateCode).native replay
  have evenBase : base.toNat % 2 = 0 := by have := c.caller.imageAligned; omega
  have position : before.pc = base + 176#64 + 162#64 := by
    rw [show before.pc = _ from shape.pc, BitVec.add_assoc]
    rfl
  have even : before.pc.toNat % 2 = 0 := by
    rw [show before.pc = _ from shape.pc]
    exact forwardEven base 338 evenBase (by decide)
  have split : update.take 57 ++ seedUpdateCopySetupImage ++ update.drop 59 = update := by decide +kernel
  have args : SegmentAccess seedUpdateCopySetupImage seedUpdateCopySetup before start :=
    segmentFromLoadedText (base + 176#64) (update.take 57) seedUpdateCopySetupImage (update.drop 59)
      seedUpdateCopySetup position even (by rw [split]; exact text.loaded) (byteLength update + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have after := text.segment args copySetup_checked.1 rfl
  have control := tailCopySetup_effect before
  have rem : n < 128 := Nat.mod_lt _ (by decide)
  have total : off + n = c.message.bytes.size := by unfold off n tailLength; exact (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have dstFit : 936 + n ≤ root.bytes := by change 936 + n ≤ 1184; omega
  have srcFit : off + n ≤ payload.bytes := total.le
  have dstValid := regionSlice_valid root 936 n c.caller.memory.frameValid dstFit
  have srcValid := regionSlice_valid payload off n c.caller.memory.payload_valid srcFit
  have dstInside (p : Addr) (hit : dst.Contains p) : root.Contains p :=
    regionSlice_inside root 936 n c.caller.memory.frameValid dstFit p hit
  have srcInside (p : Addr) (hit : src.Contains p) : payload.Contains p :=
    regionSlice_inside payload off n c.caller.memory.payload_valid srcFit p hit
  have sourceAt : start.reg 9#5 = src.base := by
    have source : start.reg 9#5 = c.view.reg 10#5 + BitVec.ofNat 64 (c.message.offset + off) :=
      control.source.trans shape.source
    rw [source, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have into : start.reg 7#5 = dst.base := by
    rw [show start.reg 7#5 = _ from control.destination, shape.context]
    change c.view.reg 2#5 - 320#64 + 72#64 = c.view.reg 2#5 - 1184#64 + 936#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have atLoop : start.pc = base + 176#64 + 170#64 := by
    rw [show start.pc = _ from control.cursor, position, BitVec.add_assoc]
    rfl
  have byteCount : start.reg 6#5 = BitVec.ofNat 64 n :=
    control.bytes.trans ((congrArg (fun p : Addr => p &&& 127#64) shape.length).trans (maskTail _ c.caller.memory.countFits))
  have read (j : Nat) (bound : j < n) : start.mem.canRead (start.reg 9#5 + BitVec.ofNat 64 j) 1 = true := by
    rw [sourceAt, show start.mem = before.mem from control.memory]
    apply replay.keepsRead
    exact logical_read_one c.caller.memory
      (.inr (.inl (srcInside _ (caller_region_contains_offset src srcValid j bound))))
  have write (j : Nat) (bound : j < n) : start.mem.canWrite (start.reg 7#5 + BitVec.ofNat 64 j) 1 = true := by
    rw [into, show start.mem = before.mem from control.memory]
    change before.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    rw [allPerm_eq_of_perm replay.permissions]
    exact logical_write_one c.caller.memory (.inr (dstInside _ (caller_region_contains_offset dst dstValid j bound)))
  refine ⟨args, ⟨after, atLoop, ?_, Nat.le_of_lt rem, byteCount, ?_, ?_, ?_, read, write⟩⟩
  · rw [show start.pc = _ from control.cursor]
    exact forwardEven before.pc 8 even (by decide)
  · intro j bound
    rw [sourceAt, into]
    apply caller_outside_delta _ dstValid
    intro overlaps
    exact c.caller.memory.frameInput _ ⟨dstInside _ overlaps, c.caller.memory.payload_inside
      (srcInside _ (caller_region_contains_offset src srcValid j bound))⟩
  · intro positive
    rw [sourceAt]
    exact c.spanRAM src srcValid positive (fun p h => .inl (.inl (c.caller.memory.payload_inside (srcInside p h))))
  · intro positive
    rw [into]
    exact c.spanRAM dst dstValid positive (fun p h => .inr (.inr (dstInside p h)))

end Crypto.SHA512Blocks.RISCV64.Caller
