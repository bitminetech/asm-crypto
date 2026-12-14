import Proofs.BlsFp12MulStandard.RISCVEntry
import Proofs.RISCV64.SavedFrame

namespace Crypto.BlsFp12MulStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta
  write64_cells_outside bv_add_sub_add_left)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.BlsFp6Inverse.RISCV64 (savedSlots)

def slotOffset (slot : FrameSlot) := 1152 + 8 * slot.index

def spillRegion (s : CPU) := regionSlice (frame s) 2992 112

theorem saved_region_valid {base : Addr} (c : Invocation base) : (spillRegion c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 2992 + 112 ≤ 3104; decide)

theorem saved_region_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (spillRegion c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 2992 + 112 ≤ 3104; decide) p held

theorem saved_region_no_work {base : Addr} (c : Invocation base) (p : Addr)
    (held : (spillRegion c.cpu).Contains p) : ¬((layout c.cpu).region .scratch).Contains p := by
  intro work
  rw [work_slice] at work
  exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by decide) (by change 2992 + 112 ≤ 3104; decide) p ⟨work, held⟩

theorem saved_region_no_sums {base : Addr} (c : Invocation base) (p : Addr)
    (held : (spillRegion c.cpu).Contains p) : ¬((layout c.cpu).region .sums).Contains p := by
  intro work
  rw [sums_slice] at work
  exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by decide) (by change 2992 + 112 ≤ 3104; decide) p ⟨work, held⟩

theorem saved_region_no_child {base : Addr} (c : Invocation base) (p : Addr)
    (held : (spillRegion c.cpu).Contains p) : ¬(layout c.cpu).child.Contains p := by
  intro hit
  have equivalent : (layout c.cpu).child = regionSlice (frame c.cpu) 0 1840 := by
    change Region.mk _ _ = Region.mk (_ + 0#64) _
    rw [BitVec.add_zero]
  rw [equivalent] at hit
  exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by decide) (by change 2992 + 112 ≤ 3104; decide) p ⟨hit, held⟩

private theorem spill_address (origin : CPU) (slot : FrameSlot) :
    ((layout origin).base .scratch) + BitVec.ofNat 64 (slotOffset slot) =
      (spillRegion origin).base + BitVec.ofNat 64 (8 * slot.index) := by
  rw [work_base]
  simp only [slotOffset, spillRegion, regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  change (frame origin).base + (1840#64 + (1152#64 + BitVec.ofNat 64 (8 * slot.index))) =
    (frame origin).base + (2992#64 + BitVec.ofNat 64 (8 * slot.index))
  rw [← BitVec.add_assoc 1840#64]
  rfl

def savedMemory (s : CPU) : Arm64.Memory :=
  savedSlots.foldl (fun m slot => m.write64 (((layout s).base .scratch) + BitVec.ofNat 64 (slotOffset slot))
    (s.reg slot.register)) s.mem

private theorem saved_positions :
    savedSlots.all (fun slot => decide (slot.index < 13 ∧ slot.register ≠ 2#5)) = true := by decide +kernel

private theorem stage_memory (origin : CPU) (slots : List FrameSlot) (s : CPU)
    (sp : s.reg 2#5 = ((layout origin).base .scratch))
    (same : ∀ r, r ≠ 2#5 → s.reg r = origin.reg r)
    (checks : slots.all (fun slot => decide (slot.index < 13 ∧ slot.register ≠ 2#5)) = true) :
    (slots.foldl spill s).mem =
      slots.foldl (fun m slot => m.write64 (((layout origin).base .scratch) + BitVec.ofNat 64 (slotOffset slot))
        (origin.reg slot.register)) s.mem := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at checks
    simp only [List.foldl_cons]
    have reg (r : Reg) : (spill s slot).reg r = s.reg r := by
      unfold CPU.reg
      rw [spill_regs]
    have mem : (spill s slot).mem = s.mem.write64 (s.reg 2#5 + BitVec.ofNat 64 (slotOffset slot))
        (s.reg slot.register) := rfl
    rw [ih _ ((reg _).trans sp) (fun r apart => (reg _).trans (same r apart)) checks.2,
      mem, sp, same _ checks.1.2]

theorem prologue_memory (s : CPU) : (prologueState s).mem = savedMemory s := by
  let reserved := (s.advance 4).put 2 (((layout s).base .scratch))
  let spilled := savedSlots.foldl spill reserved
  have eval : prologueState s = (move 19 11).step ((move 18 10).step ((move 9 12).step spilled)) := by
    unfold prologueState enter runDecoded
    rw [List.cons_append, List.foldl_cons, reserve, List.foldl_append, List.foldl_map]
    rfl
  rw [eval, move_effect, move_effect, move_effect, memory_put, memory_advance, memory_put, memory_advance, memory_put, memory_advance]
  exact stage_memory s savedSlots reserved (by simp [reserved, reg_put])
    (fun r away => by
      by_cases zero : r = (0 : Reg)
      · subst r
        exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · have z : r ≠ 0#5 := zero
        simp [reserved, reg_put, reg_advance, away, z]) saved_positions

theorem prologue_outside {base : Addr} (c : Invocation base) (p : Addr)
    (away : ¬(spillRegion c.cpu).Contains p) :
    (prologueState c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [prologue_memory]
  unfold savedMemory
  generalize c.cpu.mem = m
  have step (slot : FrameSlot) (inside : slot.index < 13) (mem : Arm64.Memory) :
      (mem.write64 (((layout c.cpu).base .scratch) + BitVec.ofNat 64 (slotOffset slot))
        (c.cpu.reg slot.register)).cells p = mem.cells p := by
    rw [spill_address]
    apply write64_cells_outside
    have fit : 8 * slot.index + 8 ≤ 112 := by omega
    let range := regionSlice (spillRegion c.cpu) (8 * slot.index) 8
    have valid : range.Valid := regionSlice_valid _ _ _ (saved_region_valid c) fit
    have notHere : ¬range.Contains p :=
      fun hit => away (regionSlice_inside _ _ _ (saved_region_valid c) fit _ hit)
    exact caller_outside_delta range valid p notHere
  have fold (slots : List FrameSlot) (mem : Arm64.Memory)
      (checks : slots.all (fun slot => decide (slot.index < 13 ∧ slot.register ≠ 2#5)) = true) :
      (slots.foldl (fun m slot => m.write64 (((layout c.cpu).base .scratch) + BitVec.ofNat 64 (slotOffset slot))
        (c.cpu.reg slot.register)) mem).cells p = mem.cells p := by
    induction slots generalizing mem with
    | nil => rfl
    | cons slot rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at checks
      rw [List.foldl_cons, ih _ checks.2]
      exact step slot checks.1.1 mem
  exact fold savedSlots m saved_positions

private theorem saved_coordinates :
    savedSlots.all (fun slot => savedSlots.all (fun other =>
      decide (other = slot ∨ ∀ i : Fin 8, 8 ≤
        (BitVec.ofNat 64 (slotOffset slot) + BitVec.ofNat 64 (Fin.val i) -
          BitVec.ofNat 64 (slotOffset other)).toNat))) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem read_write (m : Arm64.Memory) (p v : Addr) :
    (m.write64 p v).read64 p = v := by
  unfold Arm64.Memory.read64
  have digit (i : Fin 8) := Crypto.ARM64.Imported.write64_byte m p v i
  rw [digit ⟨0, by decide⟩, digit ⟨1, by decide⟩, digit ⟨2, by decide⟩, digit ⟨3, by decide⟩,
    digit ⟨4, by decide⟩, digit ⟨5, by decide⟩, digit ⟨6, by decide⟩, digit ⟨7, by decide⟩]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat' first
    | rw [BitVec.getLsbD_append]
    | rw [BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp (config := { decide := true })

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 14000 in
theorem saved_word (s : CPU) (slot : FrameSlot) (found : slot ∈ savedSlots) :
    (savedMemory s).read64 (((layout s).base .scratch) + BitVec.ofNat 64 (slotOffset slot)) =
      s.reg slot.register := by
  let p := ((layout s).base .scratch)
  let dst := p + BitVec.ofNat 64 (slotOffset slot)
  let store (m : Arm64.Memory) (f : FrameSlot) := m.write64 (p + BitVec.ofNat 64 (slotOffset f)) (s.reg f.register)
  have sep := List.all_eq_true.mp saved_coordinates slot found
  have stable (l : List FrameSlot) (m : Arm64.Memory) (inside : ∀ f ∈ l, f ∈ savedSlots)
      (ready : slot ∈ l ∨ m.read64 dst = s.reg slot.register) :
      (l.foldl store m).read64 dst = s.reg slot.register := by
    induction l generalizing m with
    | nil => simpa using ready
    | cons f rest ih =>
      rw [List.foldl_cons]
      apply ih _ (fun f h => inside f (List.mem_cons_of_mem _ h))
      have known := of_decide_eq_true (List.all_eq_true.mp sep f (inside f List.mem_cons_self))
      rcases known with h | disjoint
      · subst f
        right
        exact read_write m dst (s.reg slot.register)
      · have keeps : (store m f).read64 dst = m.read64 dst := by
          apply read64_eq_of_cells
          intro d
          apply write64_cells_outside
          unfold dst
          rw [BitVec.add_assoc, bv_add_sub_add_left]
          exact disjoint d
        rw [keeps]
        rcases ready with present | written
        · rcases List.mem_cons.mp present with equal | after
          · subst f
            have impossible := disjoint ⟨0, by decide⟩
            simp at impossible
          · exact .inl after
        · exact .inr written
  exact stable savedSlots s.mem (fun _ h => h) (.inl found)

private def reloadOp (slot : FrameSlot) : Op :=
  .core (scalar (.load .double slot.register 2 (BitVec.ofNat 64 (slotOffset slot)))
    4)

private def reload (s : CPU) (slot : FrameSlot) : CPU := (reloadOp slot).step s

private theorem reload_effect (s : CPU) (slot : FrameSlot) :
    reload s slot = (s.advance 4).put slot.register
      (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (slotOffset slot))) := rfl

private theorem reloads_effect (slots : List FrameSlot) (now : CPU)
    (ok : ∀ f ∈ slots, f.register ≠ 2#5 ∧ f.register ≠ (0 : Reg))
    (unique : ∀ a ∈ slots, ∀ b ∈ slots, a.register = b.register →
      BitVec.ofNat 64 (slotOffset a) = BitVec.ofNat 64 (slotOffset b)) :
    let out := slots.foldl reload now
    out.mem = now.mem ∧ out.reg 2#5 = now.reg 2#5 ∧
    (∀ f ∈ slots, out.reg f.register = now.mem.read64 (now.reg 2#5 + BitVec.ofNat 64 (slotOffset f))) ∧
    (∀ r, (∀ f ∈ slots, f.register ≠ r) → out.reg r = now.reg r) := by
  induction slots generalizing now with
  | nil => exact ⟨rfl, rfl, by simp, fun _ _ => rfl⟩
  | cons f rest ih =>
    have tail (r : FrameSlot) (h : r ∈ rest) := ok r (List.mem_cons_of_mem _ h)
    have tailUnique (a : FrameSlot) (ha : a ∈ rest) (b : FrameSlot) (hb : b ∈ rest) :=
      unique a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [List.foldl_cons]
    obtain ⟨mem, sp, values, others⟩ := ih (reload now f) tail tailUnique
    have untouched : (reload now f).mem = now.mem := rfl
    have sameSP : (reload now f).reg 2#5 = now.reg 2#5 := by
      rw [reload_effect, reg_put, if_neg (by decide : 2#5 ≠ (0 : Reg)), if_neg (Ne.symm (ok f List.mem_cons_self).1), reg_advance]
    refine ⟨mem.trans untouched, sp.trans sameSP, ?_, ?_⟩
    · intro g member
      rcases List.mem_cons.mp member with same | restMember
      · subst g
        by_cases replaced : ∃ x ∈ rest, x.register = f.register
        · obtain ⟨x, onTail, eq⟩ := replaced
          have address := unique x (List.mem_cons_of_mem _ onTail) f List.mem_cons_self eq
          rw [← eq, values x onTail, sameSP, untouched, address]
        · rw [others f.register (fun g h equal => replaced ⟨g,h,equal⟩), reload_effect,
            reg_put, if_pos rfl]
          by_cases zero : f.register = 0
          · exact ((ok f List.mem_cons_self).2 zero).elim
          · rw [if_neg zero]
      · exact (values g restMember).trans (by rw [untouched, sameSP])
    · intro r notSaved
      rw [others r (fun f h => notSaved f (List.mem_cons_of_mem _ h))]
      by_cases zero : r = (0 : Reg)
      · subst r
        exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · rw [reload_effect, reg_put, if_neg zero, if_neg (Ne.symm (notSaved f List.mem_cons_self)), reg_advance]

private def cleared (s : CPU) := (s.advance 4).put 10 0

private def finalState (s : CPU) : CPU :=
  let raised := (s.advance 4).put 2 (s.reg 2#5 + 1264#64)
  {raised with pc := (raised.reg 1#5 &&& ~~~1#64)}

private theorem final_reg (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (finalState s).reg r = s.reg r := by
  by_cases zero : r = 0
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · change ((s.advance 4).put 2 (s.reg 2#5 + 1264#64)).reg r = _
    have away : r ≠ (2 : Reg) := other
    rw [reg_put, if_neg zero, if_neg away, reg_advance]

private theorem final_sp (s : CPU) : (finalState s).reg 2#5 = s.reg 2#5 + 1264#64 := by
  change ((s.advance 4).put 2 (s.reg 2#5 + 1264#64)).reg (2 : Reg) = _
  simp only [reg_put, if_neg (by decide : (2 : Reg) ≠ (0 : Reg)), if_true]

private theorem final_pc (s : CPU) :
    (finalState s).pc = s.reg 1#5 &&& ~~~1#64 := by
  have ra := final_reg s 1 (by decide)
  change (finalState s).reg 1#5 = s.reg 1#5 at ra
  change (finalState s).reg 1#5 &&& ~~~1#64 = _
  rw [ra]

private theorem leave_parts (s : CPU) :
    runDecoded leave s = finalState (savedSlots.foldl reload (cleared s)) := by
  unfold leave runDecoded
  simp only [List.cons_append, List.foldl_cons, List.foldl_append, List.foldl_map]
  rfl

private theorem saved_registers :
    savedSlots.all (fun slot => decide (slot.register ≠ 2#5 ∧ slot.register ≠ (0 : Reg))) = true := by
  decide +kernel

private theorem saved_unique :
    savedSlots.all (fun one => savedSlots.all (fun two =>
      decide (one.register = two.register → slotOffset one = slotOffset two))) = true := by decide +kernel

private theorem no_status_save : ∀ slot ∈ savedSlots, slot.register ≠ 10#5 := by decide +kernel

structure Returned (origin body out : CPU) : Prop where
  memory : out.mem = body.mem
  pc : out.pc = origin.reg 1#5
  stack : out.reg 2#5 = origin.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ slot ∈ savedSlots, out.reg slot.register = origin.reg slot.register
  kept : ∀ r, r ≠ 2#5 → r ≠ 10#5 → (∀ slot ∈ savedSlots, slot.register ≠ r) → out.reg r = body.reg r

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 16000 in
theorem return_effect {base : Addr} (c : Invocation base) {s : CPU}
    (sp : s.reg 2#5 = ((layout c.cpu).base .scratch))
    (held : ∀ p, (spillRegion c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p) :
    Returned c.cpu s (runDecoded leave s) := by
  have permits (slot : FrameSlot) (hit : slot ∈ savedSlots) :=
    of_decide_eq_true (List.all_eq_true.mp saved_registers slot hit)
  have distinct (a : FrameSlot) (ha : a ∈ savedSlots) (b : FrameSlot) (hb : b ∈ savedSlots)
      (same : a.register = b.register) :
      BitVec.ofNat 64 (slotOffset a) = BitVec.ofNat 64 (slotOffset b) :=
    congrArg (BitVec.ofNat 64) (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp saved_unique a ha) b hb) same)
  let now := cleared s
  let restored := savedSlots.foldl reload now
  have nowSP : now.reg 2#5 = ((layout c.cpu).base .scratch) := by
    simp (config := {decide := true}) [now, cleared, reg_put, reg_advance, sp]
  have nowMem : now.mem = s.mem := rfl
  have nowStatus : now.reg 10#5 = 0#64 := by simp [now, cleared, reg_put]
  obtain ⟨mem, rsp, values, others⟩ := reloads_effect savedSlots now permits distinct
  have saved (slot : FrameSlot) (member : slot ∈ savedSlots) :
      restored.reg slot.register = c.cpu.reg slot.register := by
    rw [values slot member, nowMem, nowSP]
    have written := saved_word c.cpu slot member
    refine (read64_eq_of_cells _ ?_).trans written
    intro d
    apply held
    rw [spill_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    have within := (of_decide_eq_true (List.all_eq_true.mp saved_positions slot member)).1
    exact caller_region_contains_offset _ (saved_region_valid c) (8 * slot.index + Fin.val d) (by
      change 8 * slot.index + Fin.val d < 112
      have := d.isLt
      omega)
  have member : frameSlot 0 ∈ savedSlots := by decide +kernel
  have rawLink := saved (frameSlot 0) member
  have link : restored.reg 1#5 = c.cpu.reg 1#5 := rawLink
  rw [leave_parts]
  change Returned c.cpu s (finalState restored)
  refine ⟨mem.trans nowMem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [final_pc, link]
    exact aligned_link _ c.returnAligned
  · have raw : restored.reg 2#5 = now.reg 2#5 := rsp
    rw [final_sp, raw, nowSP]
    change c.cpu.reg 2 - 1264#64 + 1264#64 = _
    exact BitVec.sub_add_cancel _ _
  · rw [final_reg restored 10#5 (by decide)]
    exact (others 10 no_status_save).trans nowStatus
  · intro f member
    rw [final_reg restored f.register (permits f member).1]
    exact saved f member
  · intro r noSP noStatus notSaved
    rw [final_reg restored r noSP, others r notSaved]
    change ((s.advance 4).put 10 0).reg r = s.reg r
    by_cases zero : r = 0
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · have away : r ≠ (10 : Reg) := noStatus
      rw [reg_put, if_neg zero, if_neg away, reg_advance]

end Crypto.BlsFp12MulStandard.RISCV64
