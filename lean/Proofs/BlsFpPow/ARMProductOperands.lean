import Proofs.BlsFpPow.ARMMemory

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.ARM64 (Operands TableReads tableInput tableAddress frameAddress apart digitReads offsets)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrInverse.ARM64 (subregion subregion_valid subregion_member subregions_disjoint)

abbrev Slot := Fin 17

def slot (s : State) (i : Slot) : Region := subregion (fullStack s) (32 + 48 * i.val) 48

theorem slot_valid {base : Word} (c : Invocation base) (i : Slot) : (slot c.cpu i).Valid :=
  subregion_valid c.validStack (by change 32 + 48 * i.val + 48 ≤ 944; have := i.isLt; omega)

theorem slot_in_stack {base : Word} (c : Invocation base) (i : Slot) {p : Word}
    (here : (slot c.cpu i).Contains p) : (fullStack c.cpu).Contains p :=
  subregion_member c.validStack (by change 32 + 48 * i.val + 48 ≤ 944; have := i.isLt; omega) here

theorem slot_base (s : State) (i : Slot) : (slot s i).base = localBase s + BitVec.ofNat 64 (48 * i.val) := by
  change s.sp - 944#64 + BitVec.ofNat 64 (32 + 48 * i.val) = s.sp - 912#64 + _
  rw [BitVec.ofNat_add]
  bv_omega

theorem slot_table (s : State) (i : Fin 16) :
    (slot s ⟨i.val + 1, by have := i.isLt; omega⟩).base = tableAt (localBase s) i.val := by
  rw [slot_base]
  unfold tableAt
  rw [show 48 * (i.val + 1) = 48 + 48 * i.val by omega]

theorem callee_slot {base : Word} (c : Invocation base) (i : Slot) :
    (calleeArea c.cpu).Disjoint (slot c.cpu i) :=
  subregions_disjoint c.validStack (by change 32 + 48 * i.val + 48 ≤ 944; have := i.isLt; omega)
    (by omega)

theorem slot_separated {base : Word} (c : Invocation base) {i j : Slot} (order : i.val < j.val) :
    (slot c.cpu i).Disjoint (slot c.cpu j) :=
  subregions_disjoint c.validStack (by change 32 + 48 * j.val + 48 ≤ 944; have := j.isLt; omega)
    (by omega)

private theorem apart_of_disjoint {a b : Region} (first : a.Valid) (second : b.Valid)
    (separate : a.Disjoint b) : apart a.base a.bytes b.base b.bytes := by
  intro i inside
  apply caller_outside_delta _ first
  intro hit
  exact separate _ ⟨hit, caller_region_contains_offset _ second _ inside⟩

structure WorkingMemory {base : Word} (c : Invocation base) (s : State) : Prop where
  stack : s.sp = localBase c.cpu
  sameOutsideStack : ∀ a, ¬(fullStack c.cpu).Contains a → s.mem.cells a = c.cpu.mem.cells a
  readable : ∀ a n, c.cpu.mem.canRead a n = true → s.mem.canRead a n = true
  writable : ∀ a n, s.mem.canWrite a n = c.cpu.mem.canWrite a n

theorem WorkingMemory.of_path {base : Word} (c : Invocation base) {s : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu events s) (sp : s.sp = localBase c.cpu)
    (frame : ∀ a, ¬(fullStack c.cpu).Contains a → s.mem.cells a = c.cpu.mem.cells a) :
    WorkingMemory c s :=
  ⟨sp, frame, linked_keeps_read walk, linked_keeps_write walk⟩

namespace WorkingMemory

variable {base : Word} {c : Invocation base} {s : State} (w : WorkingMemory c s)

include w

theorem stackRead (r : Region) (valid : r.Valid) (inStack : ∀ p, r.Contains p → (fullStack c.cpu).Contains p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) : s.mem.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
  w.readable _ _ (caller_region_read _ r valid (fun p here => c.stackRead _ (inStack _ here)) _ _ fits)

theorem stackWrite (r : Region) (valid : r.Valid) (inStack : ∀ p, r.Contains p → (fullStack c.cpu).Contains p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) : s.mem.canWrite (r.base + BitVec.ofNat 64 off) 8 = true := by
  rw [w.writable]
  exact caller_region_write _ r valid (fun p here => c.stackWrite _ (inStack _ here)) _ _ fits

end WorkingMemory

private theorem table_reads (m : Memory) (a : Word)
    (word : ∀ off : Nat, off + 8 ≤ 48 → m.canRead (a + BitVec.ofNat 64 off) 8 = true) :
    TableReads m a :=
  ⟨by simpa using word 0 (by decide), word 8 (by decide), word 16 (by decide),
    word 24 (by decide), word 32 (by decide), word 40 (by decide)⟩

private theorem digits_read (m : Memory) (a : Word) (s : State) (memory : s.mem = m)
    (address : s.readReg64 .x2 = a) (reads : TableReads m a) : digitReads s offsets := by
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
    (dest : s.readReg64 .x0 = (slot c.cpu d).base)
    (left : s.readReg64 .x1 = (slot c.cpu x).base)
    (right : s.readReg64 .x2 = (slot c.cpu y).base)
    (reduced : (tableInput s.mem (slot c.cpu y).base).value < modulus) : Operands s := by
  have addr : tableAddress s = (poolArea base).base := by
    unfold tableAddress poolArea Crypto.BlsFpMul.ARM64.modulusRegion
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

end Crypto.BlsFpPow.ARM64
