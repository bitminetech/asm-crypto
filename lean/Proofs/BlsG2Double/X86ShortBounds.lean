import Proofs.BlsG2Double.X86RunSite

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def shortFrame (s : Cpu) (n : Nat) : Region := slice (stackRegion s) (312-n) n
def shortPool (base : Val) : Region := slice (poolRegion base) 0 48

theorem short_frame {start curr : Cpu} (sp : curr.regs.get .rsp = (layout start).work - 8#64)
    (n : Nat) (small : n ≤ 312) :
    (⟨curr.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) = shortFrame start n := by
  rw [sp]
  change (⟨start.regs.get .rsp - 536#64 - 8#64 - BitVec.ofNat 64 n, n⟩ : Region) =
    ⟨start.regs.get .rsp - 856#64 + BitVec.ofNat 64 (312-n), n⟩
  congr 1
  have eq : BitVec.ofNat 64 (312-n) = 312#64 - BitVec.ofNat 64 n := by
    have add : 312 - n + n = 312 := by omega
    have terms := congrArg (BitVec.ofNat 64) add
    rw [BitVec.ofNat_add] at terms
    bv_omega
  rw [eq]
  bv_omega

theorem short_valid {base : Val} (c : Invocation base) (n : Nat) (small : n ≤ 312) (positive : 0 < n) :
    (shortFrame c.cpu n).Valid :=
  slice_valid _ _ _ c.stackValid (by change _ ≤ 856; omega) positive

theorem short_inside {base : Val} (c : Invocation base) (n : Nat) (small : n ≤ 312) (positive : 0 < n) (p : Val) :
    (shortFrame c.cpu n).Contains p → (layout c.cpu).spill.Contains p := by
  have s : slice (layout c.cpu).spill (312-n) n = shortFrame c.cpu n := by
    rw [spill_slice]
    simp [slice, shortFrame]
  rw [← s]
  have childValid : (layout c.cpu).spill.Valid := by
    rw [spill_slice]
    exact slice_valid _ _ _ c.stackValid (by change 320 ≤ 856; decide) (by decide)
  exact slice_inside _ _ _ childValid (by change _ ≤ 320; omega) positive p

theorem short_link {start curr : Cpu} (sp : curr.regs.get .rsp = (layout start).work - 8#64) :
    (⟨curr.regs.get .rsp, 8⟩ : Region) = callSlot start := by
  rw [sp]
  change (⟨start.regs.get .rsp - 536#64 - 8#64, 8⟩ : Region) =
    ⟨start.regs.get .rsp - 856#64 + 312#64, 8⟩
  congr 1
  bv_omega

theorem short_link_inside {base : Val} (c : Invocation base) (p : Val) :
    (callSlot c.cpu).Contains p → (layout c.cpu).spill.Contains p := by
  have eq : slice (layout c.cpu).spill 312 8 = callSlot c.cpu := by
    rw [spill_slice]
    simp [slice, callSlot]
  rw [← eq]
  have valid : (layout c.cpu).spill.Valid := by
    rw [spill_slice]
    exact slice_valid _ _ _ c.stackValid (by change 320 ≤ 856; decide) (by decide)
  exact slice_inside _ _ _ valid (by change 312+8 ≤ 320; decide) (by decide) p

theorem short_pool_inside {base : Val} (c : Invocation base) (p : Val) :
    (shortPool base).Contains p → (poolRegion base).Contains p :=
  slice_inside _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide) p

theorem operand_width (l : Layout) (a : BlsG2Double.Operand) : (operandRegion l a).bytes = 96 := by cases a <;> rfl

theorem operand_pair (l : Layout) (a : BlsG2Double.Operand) :
    fp2Region (operandRegion l a).base = operandRegion l a := by cases a <;> rfl

theorem fp2_outside_child {base : Val} (c : Invocation base) (a : BlsG2Double.Operand) :
    (layout c.cpu).spill.Disjoint (operandRegion (layout c.cpu) a) := by
  intro p ⟨inner, op⟩
  cases a with
  | input i => exact (layout_valid c).spillInput p ⟨inner, inputSlot_inside (layout_valid c) i p op⟩
  | temporary i => exact (layout_valid c).spillWork p ⟨inner, workSlot_inside (layout_valid c) i p op⟩

structure Context (base : Val) (s : Cpu) : Prop where
  modulus : BlsFpNeg.ARM64.readWords (byteView s.mem) (poolRegion base).base = BlsFpNeg.modulusWords
  arithmetic : ∀ op, BlsFpNeg.ARM64.readWords (byteView s.mem) (arithmeticPool base op).base = BlsFpNeg.modulusWords
  inverse : s.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

structure Located (base : Val) (initial s : Cpu) (stage : Stage) : Prop extends AtLeaf (layout initial) stage s where
  pc : s.rip = calleeAddress base stage
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  live : s.ms = none

theorem operand_read {base : Val} (c : Invocation base) (a : BlsG2Double.Operand) :
    CanRead (operandRegion (layout c.cpu) a) c.authority := (region_operand c a).2

theorem operand_write {base : Val} (c : Invocation base) (i : Fin 5) :
    CanWrite (workSlot (layout c.cpu) i) c.authority :=
  fun p h => c.writeStack p (work_inside c p (workSlot_inside (layout_valid c) i p h))

theorem operand_alias {base : Val} (c : Invocation base) (i : Fin 5) (a : BlsG2Double.Operand) :
    (workSlot (layout c.cpu) i).base = (operandRegion (layout c.cpu) a).base ∨
      (workSlot (layout c.cpu) i).Disjoint (operandRegion (layout c.cpu) a) := by
  cases a with
  | input index =>
    exact .inr (fun p both => (layout_valid c).inputWork p
      ⟨inputSlot_inside (layout_valid c) index p both.2, workSlot_inside (layout_valid c) i p both.1⟩)
  | temporary index =>
    by_cases same : i = index
    · subst index
      exact .inl rfl
    · exact .inr (workSlots_disjoint (layout_valid c) i index same)

theorem operand_disjoint {base : Val} (c : Invocation base) (i : Fin 5) (a : BlsG2Double.Operand)
    (fresh : a ≠ .temporary i) : (workSlot (layout c.cpu) i).Disjoint (operandRegion (layout c.cpu) a) := by
  cases a with
  | input j =>
    exact fun p h => (layout_valid c).inputWork p
      ⟨inputSlot_inside (layout_valid c) j p h.2, workSlot_inside (layout_valid c) i p h.1⟩
  | temporary j =>
    exact workSlots_disjoint (layout_valid c) i j
      (fun same => fresh (congrArg BlsG2Double.Operand.temporary same.symm))


structure ShortRegions (start curr : Cpu) (stage : Stage) (n : Nat) : Prop where
  dest : (⟨curr.regs.get (if callee stage = .square then .rsi else .rdx), 96⟩ : Region) = workSlot (layout start) stage.output
  left : (⟨curr.regs.get .rdi, 96⟩ : Region) = operandRegion (layout start) stage.left
  right : callee stage ≠ .square → (⟨curr.regs.get .rsi, 96⟩ : Region) = operandRegion (layout start) stage.right
  stack : (⟨curr.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) = shortFrame start n
  link : (⟨curr.regs.get .rsp, 8⟩ : Region) = callSlot start

theorem short_regions {base : Val} {start curr : Cpu} {stage : Stage}
    (go : Located base start curr stage) (n : Nat) (small : n ≤ 312) : ShortRegions start curr stage n := by
  refine ⟨?_, ?_, ?_, short_frame go.stack n small, short_link go.stack⟩
  · rw [go.output]; rfl
  · rw [go.left]; exact operand_pair _ _
  · intro binary; rw [go.right binary]; exact operand_pair _ _

theorem shortFrame_link {base : Val} (c : Invocation base) (n : Nat) (small : n ≤ 312)
    (positive : 0 < n) : (shortFrame c.cpu n).Disjoint (callSlot c.cpu) :=
  slices_disjoint _ _ _ _ _ c.stackValid (by omega) (by change 312+8 ≤ 856; decide) positive (by decide)

theorem child_slot_borrow {base : Val} (c : Invocation base) (p : Val) (held : (callSlot c.cpu).Contains p) :
    (stackRegion c.cpu).Contains p := spill_inside c p (short_link_inside c p held)

theorem operand_aligned {base : Val} (c : Invocation base) (a : BlsG2Double.Operand) :
    (operandRegion (layout c.cpu) a).base.toNat % 8 = 0 := by
  have alignedWork : (layout c.cpu).work.toNat % 8 = 0 := by
    change (c.cpu.regs.get .rsp - 536#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, ← Nat.mod_mod_of_dvd (c.cpu.regs.get .rsp).toNat (by decide : 8 ∣ 16), c.alignedStack]
    decide
  have plus (p : Val) (i : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 (96*i)).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
    omega
  cases a
  · exact plus _ _ c.alignedSource
  · exact plus _ _ alignedWork

theorem nested_stack_aligned {base : Val} (c : Invocation base) {curr : Cpu}
    (sp : curr.regs.get .rsp = (layout c.cpu).work - 8#64) :
    (curr.regs.get .rsp).toNat % 16 = 8 := by
  rw [sp]
  change (c.cpu.regs.get .rsp - 536#64 - 8#64).toNat % 16 = 8
  rw [BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 544#64).toNat % 16 = 8
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.alignedStack]
  decide

end Crypto.BlsG2Double.X86_64
