import Proofs.SHA512Blocks.RISCV64OrdinaryUpdateSave

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength logical_read_one)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_read_of_bytes caller_region_read)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

def Invocation.updateSaved {base : Addr} (c : Invocation base) := seedUpdateEntered (updateEntry c.view)

theorem ordinarySavedBorrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view c.updateSaved := by
  obtain ⟨pre, path⟩ := ordinaryUpdateEntry_borrowed c
  have saved : ScopedSeedPhase c.memory.scope (updateEntry c.view) c.updateSaved :=
    ScopedSeedPhase.segment (ordinaryUpdateSave c) save_checked.1 save_checked.2 seedUpdateSave_decode
  obtain ⟨more, opened⟩ := BorrowedPhase.fromSeed saved (c.scoped.preserved path.permissions)
  exact ⟨pre ++ more, path.append opened⟩

private theorem savedOperand (s : CPU) (r : BitVec 5) (ne : r ≠ 2#5) :
    (seedUpdateEntered s).reg r = s.reg r := by
  have regs : (seedUpdateEntered s).regs = (s.put 2#5 (reservedStack s 0)).regs := (caller_enter_execution s 0).1
  have read : (seedUpdateEntered s).reg r = (s.put 2#5 (reservedStack s 0)).reg r := by unfold CPU.reg; rw [regs]
  refine read.trans ?_
  by_cases z : r = 0#5
  · subst r; rfl
  · simp [z, ne]

set_option maxRecDepth 8192 in
theorem ordinarySavedRegs {base : Addr} (c : Invocation base) :
    c.updateSaved.pc = base + 176#64 + 28#64 ∧
      c.updateSaved.reg 10#5 = c.view.reg 2#5 - 320#64 ∧ c.updateSaved.reg 11#5 = c.view.reg 10#5 := by
  let s := updateEntry c.view
  have stages := ordinaryUpdateCursor c
  have saved := caller_enter_execution s 0
  exact ⟨saved.2.1.trans (congrArg (· + 28#64) stages.1),
    (savedOperand s 10#5 (by decide)).trans stages.2.2.2.1,
    (savedOperand s 11#5 (by decide)).trans stages.2.2.2.2⟩

set_option maxRecDepth 8192 in
private theorem savedCanRead {base : Addr} (c : Invocation base) (p : Addr) (n : Nat)
    (read : c.view.mem.canRead p n = true) : c.updateSaved.mem.canRead p n = true := by
  let s := c.view
  let up := updateEntry s
  let init := initEntry s
  let first := wrapperInitSail_fromCaller c
  have saved := (caller_enter_execution s 208).2.2
  have before : (wrapperEntered s).mem.canRead p n = true :=
    (congrArg (fun m => m.canRead p n = true) saved).mpr (writeWords_canRead _ _ _ _ _ _ read)
  have initMem : init.mem = (wrapperEntered s).mem := (seedWrapperInit_effect (wrapperEntered s)).1.mem
  have after : init.mem.canRead p n = true := (congrArg (fun m => m.canRead p n = true) initMem).mpr before
  have initializedMem := (Crypto.SHA512.RISCV64.rv_effect init first.data.operands).1
  have initializedRead : (initialized s).mem.canRead p n = true :=
    (congrArg (fun m => m.canRead p n = true) initializedMem).mpr (writeWords_canRead _ _ _ _ _ _ after)
  have updatedMem : up.mem = (initialized s).mem := (seedWrapperUpdate_effect (initialized s)).1.mem
  have updateRead : up.mem.canRead p n = true := (congrArg (fun m => m.canRead p n = true) updatedMem).mpr initializedRead
  have opened : c.updateSaved.mem = _ := (caller_enter_execution up 0).2.2
  exact (congrArg (fun m => m.canRead p n = true) opened).mpr (writeWords_canRead _ _ _ _ _ _ updateRead)

private theorem descriptorFootprint (s : CPU) :
    dataEvents updateDescriptorCode s =
      [.read (s.reg 11#5 + 8#64) .double, .read (s.reg 11#5 + 16#64) .double,
       .read (s.reg 10#5 + 64#64) .double, .write (s.reg 10#5 + 64#64) .double] := by
  simp (config := {decide := true}) [updateDescriptorCode, seedUpdateInitial, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    CPU.advance, CPU.put, CPU.reg]

private theorem descriptorSplit :
    update.take 14 ++ updateDescriptorImage ++ update.drop 23 = update := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ordinaryUpdateDescriptor {base : Addr} (c : Invocation base) :
    SegmentAccess updateDescriptorImage updateDescriptorCode c.updateSaved (described (updateEntry c.view)) := by
  let s := c.updateSaved
  let root := c.memory.frame
  have native := ordinarySavedRegs c
  have first := wrapperInitSail_fromCaller c
  have entry := c.codeSlice update 176 (byteLength update + 2) (by decide +kernel) (by decide +kernel)
    (by omega) c.caller.code.updateCode
  have initializedCode := initializedKeepsText first entry
  have through := initializedCode.segment (ordinaryUpdateArgs c) seedWrapper_updateArgs_checked.1 rfl
  have code := through.segment (ordinaryUpdateSave c) save_checked.1 rfl
  obtain ⟨_, reached⟩ := ordinarySavedBorrowed c
  have context : s.reg 10#5 + 64#64 = root.base + BitVec.ofNat 64 928 := by
    rw [native.2.1]
    change c.view.reg 2#5 - 320#64 + 64#64 = c.view.reg 2#5 - 1184#64 + 928#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have alignedCtx : (s.reg 10#5 + 64#64).toNat % 8 = 0 := by
    rw [native.2.1, BitVec.toNat_add, BitVec.toNat_sub]
    change (((2^64 - 320 + (c.cpu.reg 2#5).toNat) % 2^64 + 64) % 2^64) % 8 = 0
    have fits := c.caller.stackAligned
    omega
  have descriptor : s.reg 11#5 = c.memory.input.base := native.2.2
  have readAligned (n : Nat) (h : n % 8 = 0) : (s.reg 11#5 + BitVec.ofNat 64 n).toNat % 8 = 0 :=
    aligned_add _ _ (descriptor.symm ▸ c.caller.inputAligned) (by rw [BitVec.toNat_ofNat]; omega)
  let countArea : Region := regionSlice root 928 8
  have fit : 928 + 8 ≤ root.bytes := by change 928 + 8 ≤ 1184; decide
  have countValid := regionSlice_valid root 928 8 c.caller.memory.frameValid fit
  have countIn (p : Addr) (h : countArea.Contains p) : root.Contains p :=
    regionSlice_inside root 928 8 c.caller.memory.frameValid fit p h
  have countWrite := c.spanWrite countArea countValid (fun p h => .inr (countIn p h))
  have countRam : RAMWindow (s.reg 10#5 + 64#64) 8 := by
    rw [context]
    exact c.spanRAM countArea countValid (by decide : 0 < 8) (fun p h => .inr (.inr (countIn p h)))
  have writeCount : (Access.write (s.reg 10#5 + 64#64) .double).permitted s.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨alignedCtx, ?_⟩
    rw [context]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i j
    rw [show s.mem.perm _ = _ from reached.permissions _]
    exact (allPerm_true_iff _ _ _ _).mp countWrite i j
  have readCount : (Access.read (s.reg 10#5 + 64#64) .double).permitted s.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨alignedCtx, ?_⟩
    rw [context]
    apply savedCanRead c
    have grant := caller_region_read c.view.mem countArea countValid
      (fun p h => logical_read_one c.caller.memory (.inr (.inr (.inl (countIn p h)))))
      0 8 (by change 0 + 8 ≤ 8; decide)
    simpa only [show (BitVec.ofNat 64 0 : Addr) = 0#64 from rfl, BitVec.add_zero] using grant
  have headerPart (n : Nat) (fit : n + 8 ≤ 16) (alignment : n % 8 = 0) :
      (Access.read (s.reg 11#5 + 8#64 + BitVec.ofNat 64 n) .double).permitted s.mem = true ∧
        RAMWindow (s.reg 11#5 + 8#64 + BitVec.ofNat 64 n) 8 := by
    have offset (i : Nat) (given : i < 8) :
        c.memory.header.Contains (c.memory.input.base + 8#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.caller.memory.header_valid _ (by change n + i < 16; omega)
    have ram := c.spanRAM c.memory.header c.caller.memory.header_valid (by decide : 0 < 16)
      (fun p h => .inl (.inl (c.caller.memory.header_inside h)))
    have ready := ram.offset (k := n) (size := 8) fit (by decide)
    constructor
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      refine ⟨?_, ?_⟩
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact readAligned (8 + n) (by omega)
      · rw [descriptor]
        apply savedCanRead c
        exact caller_region_read c.view.mem c.memory.header c.caller.memory.header_valid
          (fun p h => logical_read_one c.caller.memory (.inl h)) n 8 fit
    · rw [descriptor]
      exact ready
  have data (event : Access) (used : event ∈ dataEvents updateDescriptorCode s) :
      event.permitted s.mem = true ∧ RAMWindow event.span.1 event.span.2 := by
    rw [descriptorFootprint] at used
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
    rcases used with rfl | rfl | rfl | rfl
    · simpa only [show (BitVec.ofNat 64 0 : Addr) = 0#64 from rfl, BitVec.add_zero, Access.span, Width.bytes] using
        headerPart 0 (by decide) (by decide)
    · have part := headerPart 8 (by decide) (by decide)
      rw [BitVec.add_assoc] at part
      exact part
    · exact ⟨readCount, countRam⟩
    · exact ⟨writeCount, countRam⟩
  have even : s.pc.toNat % 2 = 0 := by
    rw [native.1, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod,
      BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
    have := c.caller.imageAligned
    change ((base.toNat + 176) % 2 % 2 + 0) % 2 = 0
    omega
  exact segmentFromLoadedText (base + 176#64) (update.take 14) updateDescriptorImage (update.drop 23) updateDescriptorCode
    native.1 even (by rw [descriptorSplit]; exact code.loaded) (byteLength update + 2) code.ram code.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun e h => (data e h).1) (fun e h => (data e h).2)

end Crypto.SHA512Blocks.RISCV64.Caller
