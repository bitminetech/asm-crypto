import Proofs.Ed25519PointMul.RISCV64Segments
import Proofs.Ed25519PointMul.RISCV64EntryModel
import Proofs.Poly1305.RISCV64AeadGatePath

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width Reg)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_read_of_bytes)
open Crypto.Ed25519.PublicKey.RISCV64 (snapshotCode snapshotPair CallerText
  BorrowedSailTrace observePolyCode)
open Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_read)

theorem pointSnapshot_keepsReg (s : CPU) (src : Reg) (off : Nat) (r : Reg) (preserve : r ≠ 5#5) (n : Nat) :
    (execute (snapshotCode src off n) s).reg r = s.reg r := by
  apply execute_keeps_register
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [snapshotCode, List.all_append, ih, Bool.true_and]
    change (!(some (5#5 : Reg) == some r) && (!(none == some r) && true)) = true
    simp [Ne.symm preserve]

theorem pointSnapshot_data (s : CPU) (src : Reg) (srcReg : src ≠ 5#5) (off n : Nat) (a : Access)
    (present : a ∈ dataEvents (snapshotCode src off n) s) :
    ∃ i < n, a = .read (s.reg src + wordOffset i) .double ∨
      a = .write (s.reg 2#5 + BitVec.ofNat 64 (off + 8 * i)) .double := by
  induction n with
  | zero => cases present
  | succ n ih =>
    simp only [snapshotCode, dataEvents_append, List.mem_append] at present
    rcases present with early | late
    · obtain ⟨i, fit, eq⟩ := ih early
      exact ⟨i, by omega, eq⟩
    · let mid := execute (snapshotCode src off n) s
      have data (u : CPU) : dataEvents (snapshotPair src off n) u =
          [.read (u.reg src + wordOffset n) .double,
            .write (u.reg 2#5 + BitVec.ofNat 64 (off + 8 * n)) .double] := by
        simp (config := {decide := true}) [snapshotPair, dataEvents,
          Crypto.SHA512Block.RISCV64.scalar, Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
          Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, wordOffset]
      rw [data] at late
      simp only [List.mem_cons, List.not_mem_nil, or_false] at late
      rw [pointSnapshot_keepsReg s src off src srcReg, pointSnapshot_keepsReg s src off 2#5 (by decide)] at late
      exact ⟨n, by omega, late⟩

set_option maxHeartbeats 3500000 in
private theorem neutralData (s : CPU) :
    dataEvents neutralCode s = (List.range 16).map (fun i => Access.write (s.reg 2#5 + wordOffset i) .double) := by
  simp (config := {decide := true}) [neutralCode, neutralGroup, dataEvents_append, dataEvents, execute,
    Crypto.Poly1305.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, wordOffset]
  change _ = [Access.write (s.reg 2#5 + 0#64) .double, _ , _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  simp only [BitVec.add_zero]

structure PointMulEntryMemory (s : CPU) : Prop where
  even : s.pc.toNat % 2 = 0
  frame : RAMWindow (reservedStack s 384) 496
  aligned : (reservedStack s 384).toNat % 8 = 0
  write : ∀ i < 496, s.mem.canWrite (reservedStack s 384 + BitVec.ofNat 64 i) 1 = true
  table : RAMWindow (s.reg 11#5) 128
  tableAligned : (s.reg 11#5).toNat % 8 = 0
  tableRead : ∀ i < 16, s.mem.canRead (s.reg 11#5 + wordOffset i) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem pointMulEntry_access {s : CPU} (entry : PointMulEntryMemory s) (a : Access)
    (present : a ∈ dataEvents entryCode s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let initial := mulEntryPointers s
  let copied := mulEntryBase s
  let frame := reservedStack s 384
  have snapshotSP : initial.reg 2#5 = frame := mulEntryPointers_stack s
  have snapshotSource : initial.reg 11#5 = s.reg 11#5 := mulEntryPointers_baseReg s
  have copiedSP : copied.reg 2#5 = frame := (pointSnapshot_keepsReg initial 11#5 256 2#5 (by decide) 16).trans snapshotSP
  have forFrame (off : Nat) (fit : off + 8 ≤ 496) (even : off % 8 = 0) :
      let a := Access.write (frame + BitVec.ofNat 64 off) .double
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    have aligned : (BitVec.ofNat 64 off).toNat % 8 = 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega), even]
    refine ⟨⟨aligned_add _ _ entry.aligned aligned, ?_⟩,
      entry.frame.offset (k := off) (size := 8) fit (by decide)⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i small
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have actual := (allPerm_true_iff _ _ _ _).mp (entry.write (off + i) (by omega)) 0 (by decide)
    simpa using actual
  have initEmpty (u : CPU) : dataEvents pointMulPointers u = [] := rfl
  have indexEmpty (u : CPU) : dataEvents scalarIndexCode u = [] := rfl
  simp only [entryCode_shape, dataEvents_append, List.mem_append, initEmpty, indexEmpty, List.not_mem_nil,
    or_false] at present
  rcases present with ((saved | snap) | neutral)
  · rw [caller_enter_data] at saved
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp saved
    have bounded : frameSlots.all (fun slot : FrameSlot => decide (slot.index < 13)) = true := by decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp bounded slot member)
    exact forFrame (384 + 8 * slot.index) (by omega) (by omega)
  · have initialEq : execute (callerEnter 384 ++ pointMulPointers) s = initial := by
      rw [execute_append]
      rfl
    rw [initialEq] at snap
    obtain ⟨i, fit, read | write⟩ := pointSnapshot_data initial 11#5 (by decide) 256 16 a snap
    · rw [read, snapshotSource]
      simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
      have offset : (wordOffset i).toNat % 8 = 0 := by
        rw [wordOffset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega)]
        omega
      exact ⟨⟨aligned_add _ _ entry.tableAligned offset, entry.tableRead i fit⟩,
        entry.table.offset (k := 8 * i) (size := 8) (by omega) (by decide)⟩
    · rw [write, snapshotSP]
      exact forFrame _ (by omega) (by omega)
  · have copiedEq : execute (callerEnter 384 ++ pointMulPointers ++ pointMulBaseSnapshot) s = copied := by
      rw [execute_append, execute_append]
      rfl
    rw [copiedEq, neutralData, List.mem_map] at neutral
    obtain ⟨i, member, rfl⟩ := neutral
    have fit := List.mem_range.mp member
    rw [copiedSP]
    exact forFrame _ (by omega) (by omega)


theorem entryReplay {base : Addr} (c : Call base) :
    Trace base c.cpu c.start (observePolyCode entryCode c.start) (pointMulEntry c.start) := by
  have frameBase : (stackRegion c.cpu).base + BitVec.ofNat 64 752 = reservedStack c.start 384 := by
    unfold stackRegion reservedStack
    simp only [c.startReg]
    bv_omega
  have frame : ByteArea c.start (reservedStack c.start 384) 496 := by
    rw [← frameBase]
    exact c.startStack.slice 752 496 (by decide) (by decide) (by decide)
  have read (i : Nat) (hi : i < 16) : c.start.mem.canRead (c.start.reg 11#5 + wordOffset i) 8 = true := by
    apply caller_read_of_bytes
    intro j hj
    rw [c.startReg, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    have here := caller_region_contains_offset (inputRegion c.cpu) c.inputRAM.noWrap (8 * i + j) (by change _ < 128; omega)
    exact (restricted_read (oneByte (P := (borrow base c.cpu).protected) (.inl (.inr (.inr (.inr here)))))).trans
      (c.inputRead _ here)
  have even : c.start.pc.toNat % 2 = 0 := by
    rw [show c.start.pc = base from c.entry]
    have := c.aligned
    omega
  have entry : PointMulEntryMemory c.start :=
    ⟨even, frame.ram, frame.aligned, frame.write, c.inputRAM, c.inputAligned, read⟩
  exact segment (start := 0) (count := 69) entryCode c.wrapper
    (by change c.start.pc = base + 0#64; simpa using c.entry) even
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) c.permissions (pointMulEntry_access entry)

#print axioms entryReplay

end Crypto.Ed25519.PointMul.RISCV64
