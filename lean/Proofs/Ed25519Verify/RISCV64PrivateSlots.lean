import Proofs.Ed25519Verify.RISCV64SubtractStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent Instruction Width)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Poly1305.RISCV64 (Op execute scalar dataEvents)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register)
open EthLib.Base.ByteOrder (toLE)

open private store from Proofs.Ed25519Verify.RISCV64FinalBlocks

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem WorkCursor.slotWrite {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (off n : Nat) (fit : 1280 + off + n ≤ 1888) (pos : 0 < n) :
    WriteArea (workScope root scope) s (slot s off n) := by
  rw [← slotSlice c.locals.1]
  have len : 1280 + off + n ≤ 2000 := by omega
  have valid : (workArea root).Valid := by
    change ((rootFrame root).base + 0#64).toNat + 1888 ≤ 2^64
    simpa only [BitVec.add_zero] using
      (c.stack.ram.offset (by decide : 0 + 1888 ≤ 2000) (by decide)).noWrap
  refine ⟨c.stack.ram.offset len pos, ?_, fun p h =>
    c.stack.writable _ (slot_contains c.stack.ram len h)⟩
  intro p hp
  apply Or.inl
  apply regionSlice_inside (workArea root) _ _ valid fit p
  simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hp

private theorem zero_store (s : CPU) :
    (execute zeroCode s).mem = writeWords s.mem (s.reg 2#5 + 576#64) (fun _ => 0#64) 4 := by
  simp (config := {decide := true}) only [zeroCode, execute, List.foldl, store, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_write, Width.store, writeWords,
    BitVec.add_assoc, BitVec.add_zero, Crypto.RISCV64.reg_zero, if_true, if_false,
    show (2#5 = 0#5) = False from by decide, show (5#5 = 0#5) = False from by decide,
    show (2#5 = 5#5) = False from by decide, show (5#5 = 5#5) = True from by decide]
  rfl

private theorem zero_pc (s : CPU) : (execute zeroCode s).pc = s.pc + 18#64 := by
  simp only [zeroCode, execute, List.foldl, store, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.write, BitVec.add_assoc]
  rfl

private theorem zero_data (s : CPU) :
    dataEvents zeroCode s = (List.range 4).map (fun i =>
      Access.write (s.reg 2#5 + 576#64 + BitVec.ofNat 64 (8 * i)) .double) := by
  simp (config := {decide := true}) [zeroCode, dataEvents, store, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put,
    CPU.reg, CPU.write, BitVec.add_assoc] <;> rfl

theorem WorkCursor.zeroSlot {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (pc : s.pc = base + 258#64) (board : ScalarBoard now) :
    ∃ next out, WorkCursor q env tick m begin (ev ++ observePolyCode zeroCode s) next out ∧
      out.pc = base + 276#64 ∧ fieldAt out (out.reg 2#5 + 576#64) = toLE 32 0 ∧
      (∀ p, (workScope root scope).protected p → ¬(regionSlice (rootFrame root) 1856 32).Contains p →
        out.mem.cells p = s.mem.cells p) ∧ (observePolyCode zeroCode s).length = 5 := by
  let dest := c.slotWrite 576 32 (by decide) (by decide)
  have stackSlot : (slot s 576 32) = regionSlice (rootFrame root) 1856 32 := (slotSlice c.locals.1 576 32).symm
  have native := c.stack.slice 1856 32 (by decide) (by decide) (by decide)
  have align : (slot s 576 32).base.toNat % 8 = 0 := by rw [stackSlot]; exact native.aligned
  have grants : ∀ op ∈ dataEvents LocalBlock.zero.code (view (workScope root scope) s),
      op.permitted (view (workScope root scope) s).mem = true ∧ RAMWindow op.span.1 op.span.2 := by
    change ∀ op ∈ dataEvents zeroCode (view (workScope root scope) s), _
    rw [zero_data, view_register]
    intro op ho
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
    have atWord : ((slot s 576 32).base + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 :=
      Crypto.Poly1305.RISCV64.aligned_add _ _ align (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := List.mem_range.mp hi; omega : 8 * i < 2^64)]
        omega)
    exact write_word dest (8 * i) (by have := List.mem_range.mp hi; change _ ≤ 32; omega) atWord
  have even : base.toNat % 2 = 0 := by have := q.key.caller.aligned; omega
  obtain ⟨next, out, step, result⟩ :=
    local_run .zero c.wrapper q.holdsWorkText pc even grants env (tick + ev.length) now board c.run.state
  have loc := result.locals c.locals
  refine ⟨next, out, c.advance step loc result.platform, ?_, ?_, ?_,
    by rw [observePolyCode_length]; decide +kernel⟩
  · rw [result.pc, show LocalBlock.zero.code = zeroCode from rfl, zero_pc, pc, BitVec.add_assoc]
    rfl
  · have same : out.reg 2#5 = s.reg 2#5 := loc.1.trans c.locals.1.symm
    rw [same]
    apply Vector.ext
    intro i hi
    let j : Fin 32 := ⟨i,hi⟩
    rw [field_byte out _ j]
    have place := caller_region_contains_offset _ dest.ram.noWrap i hi
    have mem := result.bytes _ (.inr (dest.owns _ place))
    change out.mem.read8 (s.reg 2#5 + 576#64 + BitVec.ofNat 64 i) = _ at mem
    rw [mem, show LocalBlock.zero.code = zeroCode from rfl, zero_store]
    let lane := i / 8
    let byte : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
    have pack : 8 * lane + byte.val = i := by dsimp [lane, byte]; omega
    have bytes := writeWords_byte s.mem (s.reg 2#5 + 576#64) (fun _ => 0#64) 4 lane byte
      (by dsimp [lane]; omega) (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, pack] at bytes
    change UInt8.ofBitVec ((writeWords s.mem (s.reg 2#5 + 576#64) (fun _ => 0#64) 4).read8 (s.reg 2#5 + 576#64 + BitVec.ofNat 64 i)) = _
    rw [bytes]
    have zeros : toLE 32 0 = Vector.replicate 32 (0 : UInt8) := by decide +kernel
    rw [zeros, Vector.getElem_replicate, BitVec.extractLsb'_zero]
    rfl
  · intro p hp no
    apply step.ran.keepsCell hp
    intro e he a ha writes
    have used := writeInData he ha writes
    rw [show LocalBlock.zero.code = zeroCode from rfl, zero_data] at used
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp used
    obtain ⟨off, width, ptr⟩ := writes
    change off < 8 at width
    change p = s.reg 2#5 + 576#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 off at ptr
    apply no
    rw [← stackSlot, ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (slot s 576 32) dest.ram.noWrap (8 * i + off)
      (by have := List.mem_range.mp hi; change _ < 32; omega)

theorem zero_slot_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 258#64) (pcR : r.pc = base + 258#64)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 276#64 ∧ outR.pc = base + 276#64 ∧
      fieldAt outL (outL.reg 2#5 + 576#64) = toLE 32 0 ∧ fieldAt outR (outR.reg 2#5 + 576#64) = toLE 32 0 ∧
      (∀ p, (workScope s scopeL).protected p → ¬(regionSlice (rootFrame s) 1856 32).Contains p →
        outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p → ¬(regionSlice (rootFrame t) 1856 32).Contains p →
        outR.mem.cells p = r.mem.cells p) ∧ ev.length = 5 := by
  obtain ⟨nextL, outL, runL, valL, zeroL, cellsL, len⟩ := left.zeroSlot pcL boardL
  obtain ⟨nextR, outR, runR, valR, zeroR, cellsR, _⟩ := right.zeroSlot pcR boardR
  have eq := localEvents_eq .zero (pcL.trans pcR.symm)
    (by rw [left.locals.1, right.locals.1, same.decode.stack])
    (left.locals.2.2.2.1.trans (same.signature.trans right.locals.2.2.2.1.symm))
    (left.locals.2.2.2.2.trans (same.flag.trans right.locals.2.2.2.2.symm))
  change observePolyCode zeroCode l = observePolyCode zeroCode r at eq
  rw [← eq] at runR
  exact ⟨_, nextL, nextR, outL, outR, runL, runR, valL, valR, zeroL, zeroR, cellsL, cellsR, len⟩

end Crypto.Ed25519.Verify.RISCV64
