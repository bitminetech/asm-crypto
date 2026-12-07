import Proofs.SHA512Blocks.RISCV64OrdinaryFinalCount
import Proofs.SHA512OneShot.RISCV64FinalizeControl

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.SHA512OneShot.RISCV64 (paddingPrefix_effect)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read allPerm_true_iff)
open Crypto.Baseline (Region)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase CallerText forwardEven segmentFromLoadedText)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 8192 in
private theorem finalMark_dataEvents (s : CPU) (bytes : Addr) (count : s.mem.read64 (s.reg 10#5 + 64#64) = bytes) :
    dataEvents seedFinalPrefix s =
      [.read (s.reg 10#5 + 64#64) .double, .write (seedBuffer s + (bytes &&& 127#64)) .byte] := by
  have word : s.mem.read64 (s.regs[10] + 64#64) = bytes := by simpa [CPU.reg] using count
  simp (config := {decide := true}) [seedFinalPrefix, dataEvents, seedBuffer, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Width.load, Width.store, CPU.advance, CPU.put, CPU.reg, word,
    BitVec.add_assoc]

theorem Invocation.spanRead {base : Addr} (call : Invocation base) (r : Region) (valid : r.Valid)
    (ready : ∀ p, r.Contains p → call.memory.reads call.message p) :
    call.view.mem.canRead r.base r.bytes = true := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    caller_region_read call.view.mem r valid (fun p h => Crypto.Keccak256.logical_read_one
      call.caller.memory (ready p h)) 0 r.bytes (by omega)

abbrev markEntry {base : Addr} (c : Invocation base) :=
  seedFinalizeEntered (arbitraryFinalEntry c.view c.message.bytes.size)

theorem ordinaryFinalSaved_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (markEntry c) := by
  obtain ⟨a, pre⟩ := ordinaryFinalEntry_borrowed c
  have save : ScopedSeedPhase c.memory.scope (arbitraryFinalEntry c.view c.message.bytes.size) (markEntry c) :=
    ScopedSeedPhase.segment (ordinaryFinalSave c) seedFinalize_frame_checked.1 seedFinalize_frame_checked.2 seedFinalizeFrame_decode
  obtain ⟨b, after⟩ := BorrowedPhase.fromSeed save (c.scoped.preserved pre.permissions)
  exact ⟨a ++ b, pre.append after⟩

private theorem frameOffset (s : Addr) : s - 320#64 = s - 1184#64 + 864#64 := by
  rw [show (1184#64 : Addr) = 320#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem markEntryGeometry {base : Addr} (c : Invocation base) :
    (markEntry c).pc = base + 464#64 + 28#64 ∧
      (markEntry c).reg 10#5 = c.view.reg 2#5 - 320#64 ∧
      (markEntry c).reg 11#5 = c.view.reg 11#5 ∧
      (markEntry c).reg 2#5 = c.view.reg 2#5 - 432#64 := by
  let f := arbitraryFinalEntry c.view c.message.bytes.size
  let g := markEntry c
  have entry := ordinaryFinalEntry c
  have enter := caller_enter_execution f 0
  have registers (r : BitVec 5) : g.reg r = (f.put 2#5 (reservedStack f 0)).reg r := by
    unfold CPU.reg
    change (if r = 0 then 0 else (execute (callerEnter 0) f).regs[r.toNat]) = _
    rw [enter.1]
  refine ⟨enter.2.1.trans (congrArg (· + 28#64) entry.pc),
    (registers 10#5).trans ((by simp [Crypto.RISCV64.reg_put] : _ = f.reg 10#5).trans entry.context),
    (registers 11#5).trans ((by simp [Crypto.RISCV64.reg_put] : _ = f.reg 11#5).trans entry.digest), ?_⟩
  rw [registers, Crypto.RISCV64.reg_put, if_pos rfl, reservedStack, show f.reg 2#5 = _ from entry.stack, BitVec.sub_sub]
  rfl

theorem countMask (n : Nat) :
    BitVec.ofNat 64 n &&& 127#64 = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (127#64).toNat = 2^7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2^64), BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt n (by decide : 0 < 128); omega)).symm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
noncomputable def ordinaryFinalMark {base : Addr} (c : Invocation base) :
    Part seedFinalPrefixImage seedFinalPrefix (markEntry c) := by
  let s := markEntry c
  let n := c.message.bytes.size
  let value := BitVec.ofNat 64 n
  let j := n % 128
  have within : j < 128 := Nat.mod_lt _ (by decide)
  have geometry := markEntryGeometry c
  have code := c.codeSlice final 464 (byteLength final + 2) (by decide +kernel) (by decide +kernel)
    (by omega) c.caller.code.finalCode
  have before : Nonempty (CallerText final (base + 464#64) (byteLength final + 2) s) := by
    obtain ⟨_, path⟩ := ordinaryFinalSaved_borrowed c
    exact ⟨code.native path⟩
  let text := Classical.choice before
  have readAt : s.reg 10#5 + 64#64 = c.memory.frame.base + 928#64 := by
    rw [geometry.2.1, frameOffset, show c.memory.frame.base = c.view.reg 2#5 - 1184#64 from rfl, BitVec.add_assoc]
    rfl
  have writeAt : seedBuffer s + (value &&& 127#64) = c.memory.frame.base + BitVec.ofNat 64 (936 + j) := by
    unfold seedBuffer
    rw [geometry.2.1, frameOffset, countMask, show c.memory.frame.base = c.view.reg 2#5 - 1184#64 from rfl,
      BitVec.add_assoc, BitVec.add_assoc]
    rw [← BitVec.add_assoc 864#64 72#64, show (864#64 : Addr) + 72#64 = 936#64 from rfl]
    exact congrArg (fun q : Addr => (c.view.reg 2#5 - 1184#64) + q) (BitVec.ofNat_add 936 j).symm
  let countSlot := regionSlice c.memory.frame 928 8
  let padSlot := regionSlice c.memory.frame (936 + j) 1
  have countValid := regionSlice_valid c.memory.frame 928 8 c.caller.memory.frameValid (by change 928 + 8 ≤ 1184; decide)
  have padFits : 936 + j + 1 ≤ c.memory.frame.bytes := by change 936 + j + 1 ≤ 1184; omega
  have padValid := regionSlice_valid c.memory.frame (936 + j) 1 c.caller.memory.frameValid padFits
  have countIn (p : Addr) (h : countSlot.Contains p) : c.memory.frame.Contains p :=
    regionSlice_inside c.memory.frame 928 8 c.caller.memory.frameValid (by change 928 + 8 ≤ 1184; decide) p h
  have padIn (p : Addr) (h : padSlot.Contains p) : c.memory.frame.Contains p :=
    regionSlice_inside c.memory.frame (936 + j) 1 c.caller.memory.frameValid padFits p h
  have source := c.spanRead countSlot countValid (fun p h => .inr (.inr (.inl (countIn p h))))
  have destination := c.spanWrite padSlot padValid (fun p h => .inr (padIn p h))
  have sourceRAM := c.spanRAM countSlot countValid (by decide : 0 < 8) (fun p h => .inr (.inr (countIn p h)))
  have destRAM := c.spanRAM padSlot padValid (by decide : 0 < 1) (fun p h => .inr (.inr (padIn p h)))
  obtain ⟨_, native⟩ := ordinaryFinalSaved_borrowed c
  have countAligned : (s.reg 10#5 + 64#64).toNat % 8 = 0 := by
    have address (sp : Addr) : sp - 320#64 + 64#64 = sp - 256#64 := by
      rw [BitVec.sub_eq_add_neg sp 320#64, BitVec.add_assoc, show -(320#64 : Addr) + 64#64 = -256#64 from rfl]
      exact (BitVec.sub_eq_add_neg sp 256#64).symm
    rw [geometry.2.1, address, BitVec.toNat_sub]
    have aligned := c.caller.stackAligned
    change (2^64 - 256 + (c.cpu.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have grant (event : Access) (used : event ∈ dataEvents seedFinalPrefix s) :
      event.permitted s.mem = true ∧ RAMWindow event.span.1 event.span.2 := by
    rw [finalMark_dataEvents s value (ordinaryFinalCount c)] at used
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
    rcases used with rfl | rfl
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨countAligned, ?_⟩, ?_⟩
      · rw [readAt]
        exact native.keepsRead _ _ source
      · simpa only [Access.span, Width.bytes, readAt] using sourceRAM
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨Nat.mod_one _, ?_⟩, ?_⟩
      · rw [writeAt]
        apply (allPerm_true_iff _ _ _ _).mpr
        intro k fits
        rw [native.permissions]
        exact (allPerm_true_iff _ _ _ _).mp destination k fits
      · simpa only [Access.span, Width.bytes, writeAt] using destRAM
  have split : final.take 14 ++ seedFinalPrefixImage ++ final.drop 24 = final := by decide +kernel
  have even : s.pc.toNat % 2 = 0 := by
    rw [geometry.1, BitVec.add_assoc]
    exact forwardEven base 492 (by have := c.caller.imageAligned; omega) (by decide)
  exact segmentFromLoadedText (base + 464#64) (final.take 14) seedFinalPrefixImage (final.drop 24) seedFinalPrefix
    geometry.1 even (by rw [split]; exact text.loaded) (byteLength final + 2) text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (grant e h).1) (fun e h => (grant e h).2)

set_option maxRecDepth 16384 in
theorem ordinaryFinalMarked_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (execute seedFinalPrefix (markEntry c)) := by
  obtain ⟨a, pre⟩ := ordinaryFinalSaved_borrowed c
  have marker := finalPrefix_borrowed (scope := c.memory.scope) _ (ordinaryFinalMark c)
  obtain ⟨b, after⟩ := BorrowedPhase.fromSeed marker (c.scoped.preserved pre.permissions)
  exact ⟨a ++ b, pre.append after⟩

end Crypto.SHA512Blocks.RISCV64.Caller
