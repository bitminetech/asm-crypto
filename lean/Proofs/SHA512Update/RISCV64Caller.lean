import Proofs.SHA512Update.RISCV64Short
import Proofs.SHA512Final.RISCV64Entry

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope Region)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlots)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven segmentFromLoadedText)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_outside_delta
  caller_region_read caller_region_write)
open Crypto.SHA512CallerRebindImage.RISCV64 (update updateFetchSuffix)
open Crypto.SHA512Blocks.RISCV64.Caller (updateDescriptorImage updateDescriptorCode updateDescriptorChecked
  skipBlocksImage skipBlocksCode skipBlocksChecked)

def stackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 864#64, 864⟩
def contextRegion (s : CPU) : Region := ⟨s.reg 10#5, 200⟩
def descriptorRegion (s : CPU) (extent : Nat) : Region := ⟨s.reg 11#5, extent⟩
def codeRegion (base : Addr) : Region := ⟨base, 2792⟩

def updateScope (base : Addr) (s : CPU) (extent : Nat) : BorrowScope where
  shared p := (descriptorRegion s extent).Contains p ∨ (codeRegion base).Contains p
  exclusive p := (contextRegion s).Contains p ∨ (stackRegion s).Contains p

structure CallerMemory (base : Addr) (s : CPU) (message : ByteList) (extent : Nat) : Prop where
  pc : s.pc = base
  baseAligned : base.toNat % 8 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  contextAligned : (s.reg 10#5).toNat % 8 = 0
  descriptorAligned : (s.reg 11#5).toNat % 8 = 0
  stackRAM : RAMWindow (stackRegion s).base 864
  contextRAM : RAMWindow (contextRegion s).base 200
  descriptorRAM : RAMWindow (descriptorRegion s extent).base extent
  imageRAM : RAMWindow base 2792
  fits : message.size ≤ extent
  layout : message.WellFormed
  encoded : EncodedByteList s.mem (s.reg 11#5) message
  contextStack : (contextRegion s).Disjoint (stackRegion s)
  contextDescriptor : (contextRegion s).Disjoint (descriptorRegion s extent)
  contextCode : (contextRegion s).Disjoint (codeRegion base)
  stackDescriptor : (stackRegion s).Disjoint (descriptorRegion s extent)
  stackCode : (stackRegion s).Disjoint (codeRegion base)
  stackRead : ∀ p, (stackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion s).Contains p → s.mem.canWrite p 1 = true
  contextRead : ∀ p, (contextRegion s).Contains p → s.mem.canRead p 1 = true
  contextWrite : ∀ p, (contextRegion s).Contains p → s.mem.canWrite p 1 = true
  descriptorRead : ∀ p, (descriptorRegion s extent).Contains p → s.mem.canRead p 1 = true
  imageRead : ∀ p, (codeRegion base).Contains p → s.mem.canRead p 1 = true
  permissions : ScopedPermissions (updateScope base s extent) s.mem
  returnEven : (s.reg 1#5).toNat % 2 = 0
  updateCode : CallerText update base (byteLength update + 2) s
  updateSuffix : s.mem.read16 (base + BitVec.ofNat 64 (byteLength update)) = updateFetchSuffix
  blocksCode : CallerText Crypto.SHA512Blocks.Image.RISCV64 (base + 608#64) 1540 s
  table : ∀ i : Fin 80, s.mem.read64 (base + 2152#64 + wordOffset i.val) = roundConstant i

theorem ram_region_valid (r : Region) (ram : RAMWindow r.base r.bytes) : r.Valid := by
  have h := ram.2
  change r.base.toNat + r.bytes ≤ 2^64
  omega

theorem CallerMemory.stack_valid {base s message extent} (c : CallerMemory base s message extent) :
    (stackRegion s).Valid := ram_region_valid _ c.stackRAM

theorem CallerMemory.context_valid {base s message extent} (c : CallerMemory base s message extent) :
    (contextRegion s).Valid := ram_region_valid _ c.contextRAM

theorem CallerMemory.descriptor_valid {base s message extent} (c : CallerMemory base s message extent) :
    (descriptorRegion s extent).Valid := ram_region_valid _ c.descriptorRAM

theorem CallerMemory.image_valid {base s message extent} (c : CallerMemory base s message extent) :
    (codeRegion base).Valid := ram_region_valid _ c.imageRAM

theorem CallerMemory.header_fits {base s message extent} (c : CallerMemory base s message extent) : 24 ≤ extent := by
  exact c.layout.1.trans (c.layout.2.2.1.trans c.fits)

theorem CallerMemory.save_gap {base s message extent} (c : CallerMemory base s message extent)
    (p : Addr) (outside : ¬ (stackRegion s).Contains p) : 104 ≤ (p - savedBase s).toNat := by
  let save := regionSlice (stackRegion s) 752 112
  have fits : 752 + 112 ≤ (stackRegion s).bytes := by change 864 ≤ 864; decide
  have off := caller_outside_delta save (regionSlice_valid _ _ _ c.stack_valid fits) p
    (fun h => outside (regionSlice_inside _ _ _ c.stack_valid fits p h))
  have same : save.base = savedBase s := by
    change s.reg 2#5 - 864#64 + 752#64 = s.reg 2#5 - 112#64
    bv_omega
  rw [same] at off
  exact (by decide : 104 ≤ 112).trans off

theorem CallerMemory.save_admission {base s message extent} (c : CallerMemory base s message extent) :
    SegmentAccess seedUpdateSaveImage (callerEnter 0) s (opened s) := by
  have even : s.pc.toNat % 2 = 0 := by
    rw [c.pc]
    have := c.baseAligned
    omega
  have aligned : (reservedStack s 0).toNat % 8 = 0 := by
    rw [reservedStack, BitVec.toNat_sub]
    have old := c.stackAligned
    change (2^64 - 112 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have frame (i : Nat) (inside : i + 8 ≤ 112) :
      s.mem.canWrite (reservedStack s 0 + BitVec.ofNat 64 i) 8 = true ∧
      RAMWindow (reservedStack s 0 + BitVec.ofNat 64 i) 8 := by
    have same : reservedStack s 0 = (stackRegion s).base + BitVec.ofNat 64 752 := by
      change s.reg 2#5 - 112#64 = s.reg 2#5 - 864#64 + 752#64
      bv_omega
    rw [same, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨caller_region_write _ _ c.stack_valid c.stackWrite _ _ (by change 752 + i + 8 ≤ 864; omega),
      c.stackRAM.offset (by omega) (by decide)⟩
  have data (event : Access) (used : event ∈ dataEvents (callerEnter 0) s) :
      event.permitted s.mem = true ∧ RAMWindow event.span.1 event.span.2 := by
    rw [caller_enter_data] at used
    obtain ⟨slot, present, rfl⟩ := List.mem_map.mp used
    have ix : slot.index < 13 := of_decide_eq_true
      (List.all_eq_true.mp (show frameSlots.all (fun k => decide (k.index < 13)) = true by decide +kernel) slot present)
    have off : (savedOffset 0 slot).toNat % 8 = 0 := by rw [savedOffset, BitVec.toNat_ofNat]; omega
    have grant := frame (8 * slot.index) (by omega)
    have eq : savedOffset 0 slot = BitVec.ofNat 64 (8 * slot.index) := by simp [savedOffset]
    exact ⟨by
      simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨aligned_add _ _ aligned off, eq.symm ▸ grant.1⟩,
      by simpa only [Access.span, Width.bytes, eq] using grant.2⟩
  have split : seedUpdateSaveImage ++ update.drop 14 = update := by decide +kernel
  exact segmentFromLoadedText base [] seedUpdateSaveImage (update.drop 14) (callerEnter 0)
    (by simpa [byteLength] using c.pc) even (by simpa only [List.nil_append, split] using c.updateCode.loaded)
    (byteLength update + 2) c.updateCode.ram c.updateCode.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun e h => (data e h).1) (fun e h => (data e h).2)

theorem opened_reads (s : CPU) (p : Addr) (n : Nat) (read : s.mem.canRead p n = true) :
    (opened s).mem.canRead p n = true := by
  rw [show (opened s).mem = _ from (caller_enter_execution s 0).2.2]
  exact writeWords_canRead _ _ _ _ _ _ read

theorem opened_writes (s : CPU) (p : Addr) (n : Nat) (write : s.mem.canWrite p n = true) :
    (opened s).mem.canWrite p n = true := by
  rw [show (opened s).mem = _ from (caller_enter_execution s 0).2.2]
  exact (writeWords_canWrite _ _ _ _ _ _).trans write

private theorem descriptor_footprint (s : CPU) :
    dataEvents updateDescriptorCode s =
      [.read (s.reg 11#5 + 8#64) .double, .read (s.reg 11#5 + 16#64) .double,
       .read (s.reg 10#5 + 64#64) .double, .write (s.reg 10#5 + 64#64) .double] := by
  simp (config := {decide := true}) [updateDescriptorCode, seedUpdateInitial, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    CPU.advance, CPU.put, CPU.reg]

theorem CallerMemory.descriptor_admission {base s message extent}
    (c : CallerMemory base s message extent) :
    SegmentAccess updateDescriptorImage updateDescriptorCode (opened s) (described s) := by
  let t := opened s
  have text := c.updateCode.segment c.save_admission save_checked.1 rfl
  have pc : t.pc = base + 28#64 := (caller_enter_execution s 0).2.1.trans (congrArg (· + 28#64) c.pc)
  have ctx := opened_register s 10#5 (by decide)
  have descriptor := opened_register s 11#5 (by decide)
  have even : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have aligned : t.pc.toNat % 2 = 0 := pc.symm ▸ forwardEven base 28 even (by decide)
  have part (off : Nat) (fit : off + 8 ≤ extent) (aligned : (BitVec.ofNat 64 off).toNat % 8 = 0) :
      (Access.read (t.reg 11#5 + BitVec.ofNat 64 off) .double).permitted t.mem = true ∧
      RAMWindow (t.reg 11#5 + BitVec.ofNat 64 off) 8 := by
    rw [descriptor]
    exact ⟨by
      simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨aligned_add _ _ c.descriptorAligned aligned,
        opened_reads _ _ _ (caller_region_read _ _ c.descriptor_valid c.descriptorRead off 8 fit)⟩,
      c.descriptorRAM.offset fit (by decide)⟩
  have ctxRead : (Access.read (t.reg 10#5 + 64#64) .double).permitted t.mem = true := by
    rw [ctx]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned_add _ _ c.contextAligned (by decide),
      opened_reads _ _ _ (caller_region_read _ _ c.context_valid c.contextRead 64 8 (by change 72 ≤ 200; decide))⟩
  have ctxWrite : (Access.write (t.reg 10#5 + 64#64) .double).permitted t.mem = true := by
    rw [ctx]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned_add _ _ c.contextAligned (by decide),
      opened_writes _ _ _ (caller_region_write _ _ c.context_valid c.contextWrite 64 8 (by change 72 ≤ 200; decide))⟩
  have ctxRAM : RAMWindow (t.reg 10#5 + 64#64) 8 := by
    rw [ctx]
    exact c.contextRAM.offset (k := 64) (by decide) (by decide)
  have data (access : Access) (used : access ∈ dataEvents updateDescriptorCode t) :
      access.permitted t.mem = true ∧ RAMWindow access.span.1 access.span.2 := by
    rw [descriptor_footprint] at used
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
    have fit := c.header_fits
    rcases used with rfl | rfl | rfl | rfl
    · exact part 8 (by omega) (by decide)
    · exact part 16 (by omega) (by decide)
    · exact ⟨ctxRead, ctxRAM⟩
    · exact ⟨ctxWrite, ctxRAM⟩
  have split : update.take 14 ++ updateDescriptorImage ++ update.drop 23 = update := by decide +kernel
  exact segmentFromLoadedText base (update.take 14) updateDescriptorImage (update.drop 23) updateDescriptorCode
    pc aligned (by rw [split]; exact text.loaded) (byteLength update + 2) text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (data e h).1) (fun e h => (data e h).2)

noncomputable def CallerMemory.opening {base s message extent} (c : CallerMemory base s message extent) : Opening base s := by
  refine ⟨c.pc, c.save_admission, c.descriptor_admission, ?_, ?_, ?_⟩
  · intro i
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact c.save_gap _ (fun h => c.stackDescriptor _
      ⟨h, caller_region_contains_offset _ c.descriptor_valid _ (by change 8 + i.val < extent; have := i.isLt; have := c.header_fits; omega)⟩)
  · intro i
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add]
    exact c.save_gap _ (fun h => c.stackDescriptor _
      ⟨h, caller_region_contains_offset _ c.descriptor_valid _ (by change 16 + i.val < extent; have := i.isLt; have := c.header_fits; omega)⟩)
  · intro i
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact c.save_gap _ (fun h => c.contextStack _
      ⟨caller_region_contains_offset _ c.context_valid _ (by change 64 + i.val < 200; have := i.isLt; omega), h⟩)

theorem CallerMemory.described_text {base s message extent}
    (c : CallerMemory base s message extent) :
    CallerText update base (byteLength update + 2) (described s) :=
  (c.updateCode.segment c.save_admission save_checked.1 rfl).segment c.descriptor_admission updateDescriptorChecked.1 rfl

theorem CallerMemory.fresh_gate_admission {base s message extent}
    (c : CallerMemory base s message extent) (fresh : fill s = 0#64) :
    SegmentAccess skipBlocksImage skipBlocksCode (described s) (afterGate s) := by
  let t := described s
  let pre := update.take 48
  let post := update.drop 50
  have split : pre ++ skipBlocksImage ++ post = update := by decide +kernel
  have effect := (described_replays (scope := updateScope base s extent) c.opening).2
  have pc : t.pc = base + 138#64 := by rw [show t.pc = _ from effect.cursor, if_pos fresh]
  have evenBase : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have even : t.pc.toNat % 2 = 0 := pc.symm ▸ forwardEven base 138 evenBase (by decide)
  have none : dataEvents skipBlocksCode t = [] := rfl
  exact segmentFromLoadedText base pre skipBlocksImage post skipBlocksCode pc even
    (by rw [split]; exact c.described_text.loaded) (byteLength update + 2) c.described_text.ram c.described_text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by rw [none]; simp) (by rw [none]; simp)

end Crypto.SHA512Update.RISCV64
