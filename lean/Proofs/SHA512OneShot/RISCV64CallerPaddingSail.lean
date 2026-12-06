import Proofs.SHA512OneShot.RISCV64CallerFinalEntrySail
import Proofs.SHA512OneShot.RISCV64FinalMarkAdmission
import Proofs.SHA512OneShot.RISCV64FinalPadAdmission
import Proofs.SHA512OneShot.RISCV64PadBlockSail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (execute aligned_add)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_observed forwardEven shaReadFromBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (logical_read_one logical_write_one)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

abbrev Invocation.countWord {base : Addr} (call : Invocation base) := BitVec.ofNat 64 call.message.bytes.size

theorem callerTailSize {base : Addr} (call : Invocation base) : call.countWord.toNat % 128 = call.tail := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.caller.memory.countFits]

theorem callerTailWord {base : Addr} (call : Invocation base) : call.countWord &&& 127#64 = BitVec.ofNat 64 call.tail := by
  apply BitVec.eq_of_toNat_eq
  rw [tailCount, callerTailSize call, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by have h : call.tail < 128 := Nat.mod_lt call.message.bytes.size (by decide); omega)).symm

private theorem frameAlignment {base : Addr} (call : Invocation base) : call.floor.toNat % 8 = 0 := by
  have h : (call.view.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
  unfold Invocation.floor
  rw [BitVec.toNat_sub]
  change (2^64 - 1184 + (call.view.reg 2#5).toNat) % 2^64 % 8 = 0
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem callerMarkMemory {base : Addr} (call : Invocation base) :
    FinalMarkMemory (base + 384#64) call.finalEntered call.countWord := by
  let s := call.finalEntered
  let pad := call.tail
  let root := call.floor
  have f := finalEntryGeometry call
  have pc : s.pc = base + 384#64 + 28#64 := by simpa only [BitVec.add_assoc] using f.pc
  have ctx : s.reg 10#5 + 64#64 = root + 928#64 := by rw [show s.reg 10#5 = _ from f.context, BitVec.add_assoc]; rfl
  have address : seedBuffer s + (call.countWord &&& 127#64) = root + BitVec.ofNat 64 (936 + pad) := by
    rw [show seedBuffer s = _ from f.buffer, callerTailWord call, BitVec.add_assoc, BitVec.ofNat_add]
  have valid : pad < 128 := Nat.mod_lt _ (by decide)
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  obtain ⟨_, path⟩ := callerFinalEntered_trace call
  have code := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  refine ⟨code, pc, ?_, f.data.length, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 28 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  · rw [ctx]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨aligned_add _ _ (frameAlignment call) (by decide), ?_⟩
    apply path.keepsRead _ 8
    apply shaReadFromBytes
    intro j hj
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 928 = 928#64 from rfl, ← BitVec.ofNat_add]
    exact logical_read_one call.caller.memory (.inr (.inr (.inl (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 928 + j < 1184; omega)))))
  · rw [address]
    simp only [Access.permitted, Width.bytes, Nat.mod_one]
    change s.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    rw [allPerm_eq_of_perm path.permissions]
    exact logical_write_one call.caller.memory (.inr (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 936 + pad < 1184; omega)))
  · rw [ctx]
    exact frameRAM.offset (k := 928) (size := 8) (by change 928 + 8 ≤ 1184; decide) (by decide)
  · rw [address]
    exact frameRAM.offset (k := 936 + pad) (size := 1) (by change 936 + pad + 1 ≤ 1184; omega) (by decide)

def callerMarkPlacement {base : Addr} (call : Invocation base) :=
  finalMark_fromMemory (callerMarkMemory call)

abbrev Invocation.marked {base : Addr} (call : Invocation base) := execute seedFinalPrefix call.finalEntered

theorem callerMarked_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.marked := by
  obtain ⟨_, prefixTrace⟩ := callerFinalEntered_trace call
  have mark := borrowedSegment_observed (callerMarkPlacement call) (by decide +kernel) (by decide +kernel)
    finalPrefix_decode (call.scoped.preserved prefixTrace.permissions)
  exact ⟨_, prefixTrace.append mark⟩

set_option maxRecDepth 8192 in
theorem callerFinalZeroMemory {base : Addr} (call : Invocation base) :
    FinalPadMemory (base + 384#64) call.marked (call.tail + 1) := by
  have f := finalEntryGeometry call
  have mark := paddingPrefix_effect call.finalEntered call.countWord f.data.length
  have loc : call.marked.pc = base + 384#64 + 62#64 := by
    rw [show call.marked.pc = _ from mark.cursor, f.pc]
    simp only [BitVec.add_assoc]
    rfl
  have buffer : call.marked.reg 18#5 = call.floor + 936#64 := mark.buffer.trans f.buffer
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  obtain ⟨_, path⟩ := callerMarked_trace call
  have code := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel)
    call.caller.code.finalCode).native path
  have first : call.marked.reg 5#5 = BitVec.ofNat 64 (call.tail + 1) := by
    rw [show call.marked.reg 5#5 = _ from mark.index, callerTailWord call, BitVec.ofNat_add]
  refine ⟨code, loc, ?_, by have h : call.tail < 128 := Nat.mod_lt call.message.bytes.size (by decide); omega,
    first, mark.limit, ?_, ?_⟩
  · rw [loc]
    have h := call.caller.imageAligned
    exact forwardEven _ 62 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  · rw [buffer]
    exact frameRAM.offset (k := 936) (size := 128) (by change 936 + 128 ≤ 1184; decide) (by decide)
  · intro j hj
    change call.marked.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    rw [allPerm_eq_of_perm path.permissions, buffer, BitVec.add_assoc, ← show BitVec.ofNat 64 936 = 936#64 from rfl,
      ← BitVec.ofNat_add]
    exact logical_write_one call.caller.memory (.inr (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 936 + j < 1184; omega)))

def callerPaddingPlacement {base : Addr} (call : Invocation base) : PaddedPlacement call.finalEntered call.countWord := by
  have zeros := finalZeroPad_fromMemory (callerFinalZeroMemory call)
  have count : 128 - (call.tail + 1) = 127 - call.countWord.toNat % 128 := by rw [callerTailSize call]; omega
  exact ⟨callerMarkPlacement call, count ▸ zeros⟩

end Crypto.SHA512OneShot.RISCV64
