import Proofs.BlsFpPow.ARMStandardResources

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.ARM64 (StagedOperands TableReads tableInput stagedTableAddress frameAddress apart offsets)
open Crypto.BlsFpPow.ARM64 (fullStack localBase read_words_of_cells)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrInverse.ARM64 (subregion_member)

private theorem apart_of_disjoint {a b : Region} (first : a.Valid) (second : b.Valid)
    (separate : a.Disjoint b) : apart a.base a.bytes b.base b.bytes := by
  intro i inside
  apply caller_outside_delta _ first
  intro hit
  exact separate _ ⟨hit, caller_region_contains_offset _ second _ inside⟩

private theorem table_reads (m : Memory) (a : Word)
    (word : ∀ off : Nat, off + 8 ≤ 48 → m.canRead (a + BitVec.ofNat 64 off) 8 = true) :
    TableReads m a :=
  ⟨by simpa using word 0 (by decide), word 8 (by decide), word 16 (by decide),
    word 24 (by decide), word 32 (by decide), word 40 (by decide)⟩

private theorem digits_read (m : Memory) (a : Word) (s : State) (memory : s.mem = m)
    (address : s.readReg64 .x1 = a) (reads : TableReads m a) :
    ∀ off ∈ offsets, s.mem.canRead (s.readReg64 .x1 + off) 8 = true := by
  intro off member
  rw [memory, address]
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using reads.first
  · exact reads.second
  · exact reads.third
  · exact reads.fourth
  · exact reads.fifth
  · exact reads.sixth

private theorem insideProductFrame {base : Word} (c : Invocation base) {p : Word}
    (here : (calleeArea c.cpu).Contains p) : (fullStack c.cpu).Contains p :=
  subregion_member c.validStack (by change 0 + 32 ≤ 944; decide) here

theorem child_operands {base : Word} (c : Invocation base) {s : State} (w : WorkingMemory c s)
    (d x y : Slot) (pc : s.pc = productBase base)
    (dest : s.readReg64 .x2 = (slot c.cpu d).base)
    (left : s.readReg64 .x0 = (slot c.cpu x).base)
    (right : s.readReg64 .x1 = (slot c.cpu y).base)
    (reduced : (tableInput s.mem (slot c.cpu y).base).value < modulus) : StagedOperands s := by
  have addr : stagedTableAddress s = (poolArea base).base := by
    unfold stagedTableAddress poolArea Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion
    rw [pc]
  have frame : frameAddress s = (calleeArea c.cpu).base := by
    rw [frameAddress, w.stack, callee_top]
  have frameAligned : (frameAddress s &&& 15#64) = 0#64 := by
    rw [frame, callee_top]
    change (c.cpu.sp - 912#64 - 32#64) &&& 15#64 = 0#64
    have frameSize : ∀ sp : Word, sp - 912#64 - 32#64 = sp - 944#64 := by
      intro sp
      bv_omega
    rw [frameSize]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 944#64
      (beq_iff_eq.mp c.stackAligned) (by decide)
  have slotRead (j : Slot) : TableReads s.mem (slot c.cpu j).base :=
    table_reads _ _ (w.stackRead _ (slot_valid c j) (fun _ => slot_in_stack c j))
  have poolRead (off : Nat) (fits : off + 8 ≤ 56) :
      s.mem.canRead ((poolArea base).base + BitVec.ofNat 64 off) 8 = true :=
    w.readable _ _ (caller_region_read _ _ c.validPool c.poolRead _ _ fits)
  have stackPool : (fullStack c.cpu).Disjoint (poolArea base) := fun a h =>
    c.constantsDisjoint a (.inr h.1) (.inr h.2)
  have poolCell : SameCellsOn (poolArea base).Contains s.mem c.cpu.mem :=
    fun a h => w.sameOutsideStack a (fun inStack => stackPool a ⟨inStack, h⟩)
  have outputStack : (slot c.cpu d).Disjoint (calleeArea c.cpu) :=
    fun a h => callee_slot c d a ⟨h.2, h.1⟩
  refine ⟨left.symm ▸ slotRead x, digits_read _ _ s rfl right (slotRead y), right.symm ▸ reduced,
    addr.symm ▸ table_reads _ _ (fun off h => poolRead off (by omega)), addr.symm ▸ poolRead 48 (by decide),
    ?_, ?_, ?_, frameAligned, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [addr, ← c.inverseMatch]
    apply read64_eq_of_cells
    intro j
    change s.mem.cells ((poolArea base).base + BitVec.ofNat 64 48 + BitVec.ofNat 64 j.val) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact poolCell _ (caller_region_contains_offset _ c.validPool _ (by change 48 + j.val < 56; exact Nat.add_lt_add_left j.isLt _))
  · rw [addr, ← c.poolMatch]
    exact read_words_of_cells _ _ _ c.validPool (by change 48 ≤ 56; decide) poolCell
  · intro i
    rw [dest, Nat.mul_comm i.val 8]
    exact w.stackWrite _ (slot_valid c d) (fun _ => slot_in_stack c d) _ (by change _ ≤ 48; have := i.isLt; omega)
  · intro i
    rw [frame]
    exact w.stackRead _ c.callee_valid (fun _ => insideProductFrame c) _ (by change _ ≤ 32; have := i.isLt; omega)
  · intro i
    rw [frame]
    exact w.stackWrite _ c.callee_valid (fun _ => insideProductFrame c) _ (by change _ ≤ 32; have := i.isLt; omega)
  · rw [frame, left]
    exact apart_of_disjoint c.callee_valid (slot_valid c x) (callee_slot c x)
  · rw [frame, right]
    exact apart_of_disjoint c.callee_valid (slot_valid c y) (callee_slot c y)
  · rw [frame, addr]
    exact apart_of_disjoint c.callee_valid c.validPool (fun a h => stackPool a ⟨insideProductFrame c h.1, h.2⟩)
  · rw [frame, dest]
    exact apart_of_disjoint (slot_valid c d) c.callee_valid outputStack

end Crypto.BlsFpPow.ARM64.Standard
