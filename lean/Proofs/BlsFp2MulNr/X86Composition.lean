import Proofs.BlsFp2MulNr.X86Linked
import Proofs.BlsFp2MulNr.Limbs
import Proofs.BlsFp12Conjugate.Fp6Memory
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsFp2MulNr.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_memory frame_saved_outside)

set_option maxRecDepth 18000

def field (addr : Val) : Region := ⟨addr, 48⟩
def whole (addr : Val) : Region := ⟨addr, 96⟩
def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 112#64, 112⟩
def saved (s : Cpu) : Region := slice (stack s) 64 48
def scratch (s : Cpu) : Region := slice (stack s) 8 48
def nestedLink (s : Cpu) : Region := slice (stack s) 0 8
def outerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def pool (s : Cpu) : Region := field (CallSite.callee .difference s.rip + BitVec.ofNat 64 Crypto.BlsFpSub.x86ModulusOffset)

def readCoefficients (m : Arm64.Memory) (addr : Val) : Crypto.BlsFp2Add.Coefficients :=
  ⟨readWords m addr, readWords m (addr + 48#64)⟩
def difference (s : Cpu) := Crypto.BlsFpSub.subtractResidues (readCoefficients (byteView s.mem) (input s)).c0
  (readCoefficients (byteView s.mem) (input s)).c1
def total (s : Cpu) := Crypto.BlsFpAdd.addResidues (readCoefficients (byteView s.mem) (input s)).c0
  (readCoefficients (byteView s.mem) (input s)).c1

structure Boundary (s : Cpu) : Prop where
  live : s.ms = none
  sourceValid : (whole (input s)).Valid
  outputValid : (whole (output s)).Valid
  stackValid : (stack s).Valid
  poolValid : (pool s).Valid
  linkValid : (outerLink s).Valid
  shares : output s = input s ∨ (whole (output s)).Disjoint (whole (input s))
  stackInput : (stack s).Disjoint (whole (input s))
  stackOutput : (stack s).Disjoint (whole (output s))
  stackPool : (stack s).Disjoint (pool s)
  stackLink : (stack s).Disjoint (outerLink s)
  outputPool : (whole (output s)).Disjoint (pool s)
  outputLink : (whole (output s)).Disjoint (outerLink s)
  canonicalInput : (readCoefficients (byteView s.mem) (input s)).canonical
  modulus : readWords (byteView s.mem) (pool s).base = modulusWords
  targets : ∀ site : CallSite, canonical (site.callee s.rip) = true
  links : ∀ site : CallSite, canonical (site.resume s.rip) = true
  returnCanonical : canonical (s.mem.readSize .q (outerLink s).base) = true

def subArgs (s : Cpu) := execute beforeSub s
def subEntry (s : Cpu) := CallSite.difference.entered s.rip (subArgs s)
def afterSub (s : Cpu) := execute Crypto.BlsFpSub.X86_64.program (subEntry s)
def addArgs (s : Cpu) := execute beforeAdd (afterSub s)
def addEntry (s : Cpu) := CallSite.sum.entered s.rip (addArgs s)
def afterAdd (s : Cpu) := execute Crypto.BlsFpAdd.X86_64.program (addEntry s)

def baseMemory (s : Cpu) := byteView (pushedMemory s 6)
def spill (s : Cpu) := (baseMemory s).write64 (nestedLink s).base (CallSite.difference.resume s.rip)
def afterDifference (s : Cpu) := writeWords (spill s) (temporary s) (difference s)
def beforeSum (s : Cpu) := (afterDifference s).write64 (nestedLink s).base (CallSite.sum.resume s.rip)
def partialSum (s : Cpu) := Crypto.BlsFpSub.addLimbs (readCoefficients (byteView s.mem) (input s)).c0
  (readCoefficients (byteView s.mem) (input s)).c1 |>.1
def afterSum (s : Cpu) := writeWords (writeWords (beforeSum s) (output s + 48#64) (partialSum s))
  (output s + 48#64) (total s)

theorem saved_addr (s : Cpu) : (saved s).base = savedBase s := by
  simp [saved, stack, slice, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
theorem scratch_eq (s : Cpu) : scratch s = field (temporary s) := by
  simp [scratch, stack, slice, field, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
theorem nested_addr (s : Cpu) : (nestedLink s).base = temporary s - 8#64 := by
  simp [nestedLink, stack, slice, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
theorem scratch_valid (s : Cpu) (b : Boundary s) : (field (temporary s)).Valid :=
  scratch_eq s ▸ slice_valid _ 8 48 b.stackValid (by change 8+48 ≤ 112; decide) (by decide)
theorem nested_valid (s : Cpu) (b : Boundary s) : (nestedLink s).Valid :=
  slice_valid _ 0 8 b.stackValid (by change 0+8 ≤ 112; decide) (by decide)
theorem scratch_inside (s : Cpu) (b : Boundary s) (p : Val) (h : (field (temporary s)).Contains p) :
    (stack s).Contains p := by
  have held : (scratch s).Contains p := (scratch_eq s).symm ▸ h
  exact slice_inside _ 8 48 b.stackValid (by change 8+48 ≤ 112; decide) (by decide) p held
theorem nested_inside (s : Cpu) (b : Boundary s) (p : Val) (h : (nestedLink s).Contains p) :
    (stack s).Contains p :=
  slice_inside _ 0 8 b.stackValid (by change 0+8 ≤ 112; decide) (by decide) p h

theorem low_slice (addr : Val) : slice (whole addr) 0 48 = field addr := by simp [slice, field, whole]

theorem base_preserves (s : Cpu) (b : Boundary s) (p : Val) (away : ¬(stack s).Contains p) :
    (baseMemory s).cells p = (byteView s.mem).cells p := by
  have valid : (saved s).Valid := slice_valid _ 64 48 b.stackValid (by change 64+48 ≤ 112; decide) (by decide)
  have outside : ¬(saved s).Contains p := fun h =>
    away (slice_inside _ 64 48 b.stackValid (by change 64+48 ≤ 112; decide) (by decide) p h)
  have gap := caller_outside_delta _ valid p outside
  rw [saved_addr] at gap
  have bytes := frame_saved_outside .entry s p gap
  rw [frame_saved_memory] at bytes
  exact congrArg (fun value => some (none,value)) bytes

private theorem link_preserves (s : Cpu) (b : Boundary s) (p : Val)
    (away : ¬(stack s).Contains p) (m : Arm64.Memory) (v : Val) :
    (m.write64 (nestedLink s).base v).cells p = m.cells p :=
  write64_cells_outside _ _ _ _ (caller_outside_delta _ (nested_valid s b) p
    (fun hit => away (nested_inside s b p hit)))

theorem spill_preserves (s : Cpu) (b : Boundary s) (p : Val) (away : ¬(stack s).Contains p) :
    (spill s).cells p = (byteView s.mem).cells p :=
  (link_preserves s b p away _ _).trans (base_preserves s b p away)

theorem before_sum_preserves (s : Cpu) (b : Boundary s) (p : Val) (away : ¬(stack s).Contains p) :
    (beforeSum s).cells p = (byteView s.mem).cells p := by
  apply (link_preserves s b p away _ _).trans
  exact (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 p
    (caller_outside_delta _ (scratch_valid s b) p (fun h => away (scratch_inside s b p h)))).trans
    (spill_preserves s b p away)

private theorem original (s : Cpu) (b : Boundary s) (m : Arm64.Memory)
    (frame : ∀ p, ¬(stack s).Contains p → m.cells p = (byteView s.mem).cells p)
    (off : Nat) (fit : off+48 ≤ 96) :
    readWords m (input s + BitVec.ofNat 64 off) = readWords (byteView s.mem) (input s + BitVec.ofNat 64 off) := by
  apply words_agree _ _ (slice_valid (whole (input s)) off 48 b.sourceValid fit (by decide))
  exact fun p held => frame p (fun inside => b.stackInput p ⟨inside,
    slice_inside (whole (input s)) off 48 b.sourceValid fit (by decide) p held⟩)

private theorem original_pool (s : Cpu) (b : Boundary s) (m : Arm64.Memory)
    (frame : ∀ p, ¬(stack s).Contains p → m.cells p = (byteView s.mem).cells p) :
    readWords m (pool s).base = modulusWords := by
  rw [← b.modulus]
  exact words_agree _ _ b.poolValid (fun p held => frame p (fun inside => b.stackPool p ⟨inside, held⟩))

private theorem clean_nested (s : Cpu) (b : Boundary s) (p : Val) (held : (nestedLink s).Contains p) :
    ¬(field (temporary s)).Contains p := by
  have apart := slices_disjoint (stack s) 0 8 8 48 b.stackValid (by decide)
    (by change 8+48 ≤ 112; decide) (by decide) (by decide)
  intro hit
  have sh : (scratch s).Contains p := (scratch_eq s).symm ▸ hit
  exact apart p ⟨held, sh⟩

private theorem body_saved (ops : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ ops, i ∈ Crypto.BlsFpSub.X86_64.body) (r : GPR) (kept : r ∉ Crypto.BlsFpSub.X86_64.clobbers) :
    (execute ops s).regs.get r = s.regs.get r := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := Crypto.BlsFpSub.X86_64.body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans
      (unchanged r (Crypto.BlsFpSub.X86_64.keeps_unclobbered i (within _ (by simp)) r kept))

theorem words_view (s : Cpu) (p : Val) :
    Crypto.BlsFpNeg.X86_64.memoryWords s p = readWords (byteView s.mem) p := by
  simp only [Crypto.BlsFpNeg.X86_64.memoryWords, readWords, byteView_read64]

set_option maxHeartbeats 2600000 in
private theorem subtract_leaf (s : Cpu) (live : s.ms = none)
    (table : Crypto.BlsFpNeg.X86_64.memoryWords s (Crypto.BlsFpSub.X86_64.modulusAddress s.rip) = modulusWords)
    (apart : Crypto.BlsFpSub.X86_64.PoolOutside s)
    (linkOutside : ∀ j : Fin 8, 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat)
    (returnOK : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpSub.X86_64.program s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdi)
      (Crypto.BlsFpSub.subtractResidues (readWords (byteView s.mem) (s.regs.get .rsi)) (readWords (byteView s.mem) (s.regs.get .rdx))) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 := by
  let before := execute Crypto.BlsFpSub.X86_64.body s
  obtain ⟨written, running⟩ := Crypto.BlsFpSub.X86_64.body_serial s live table apart
  have sp : before.regs.get .rsp = s.regs.get .rsp :=
    body_saved Crypto.BlsFpSub.X86_64.body s live (fun _ h => h) _ (by decide)
  have link : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [sp, byteView_read64, byteView_read64, written, Crypto.BlsFpNeg.X86_64.writeWords]
    exact Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun j =>
      Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (linkOutside j))
  have ready : before.stopped = false := by simp [Cpu.stopped, show before.ms = none from running]
  rw [Crypto.BlsFpSub.X86_64.program_end s, return_effect before ready (by rw [link]; exact returnOK)]
  exact ⟨by simpa only [words_view] using written, running, link, by rw [Regs.get_set_same, sp]⟩


structure Subtracted (s : Cpu) : Prop where
  memory : byteView (afterSub s).mem = afterDifference s
  pc : (afterSub s).rip = s.rip + 37#64
  rsp : (afterSub s).regs.get .rsp = temporary s
  live : (afterSub s).ms = none
  savedDst : (afterSub s).regs.get .rbx = output s
  savedSrc : (afterSub s).regs.get .rbp = input s

set_option maxHeartbeats 4200000 in
theorem subtract_effect (s : Cpu) (b : Boundary s) : Subtracted s := by
  have p : Prepared s (subArgs s) := prepared s b.live
  let site := CallSite.difference
  let u := subEntry s
  have dst : u.regs.get .rdi = temporary s := (called_register site s.rip _ _ (by decide)).trans p.target
  have lhs : u.regs.get .rsi = input s := (called_register site s.rip _ _ (by decide)).trans p.left
  have rhs : u.regs.get .rdx = input s + 48#64 := (called_register site s.rip _ _ (by decide)).trans p.right
  have stk : u.regs.get .rsp = (nestedLink s).base := by
    change (site.entered s.rip (subArgs s)).regs.get .rsp = _
    rw [CallSite.entered, Regs.get_set_same, p.rsp, nested_addr]
  have mem : byteView u.mem = spill s := by
    change byteView (site.entered s.rip (subArgs s)).mem = _
    rw [CallSite.entered, byteView_write64, p.mem, p.rsp, spill, baseMemory, nested_addr]
  have live : u.ms = none := p.live
  have tableAddr : Crypto.BlsFpSub.X86_64.modulusAddress u.rip = (pool s).base := rfl
  have table : Crypto.BlsFpNeg.X86_64.memoryWords u (Crypto.BlsFpSub.X86_64.modulusAddress u.rip) = modulusWords := by
    rw [words_view, mem, tableAddr]
    exact original_pool s b _ (spill_preserves s b)
  have apart : Crypto.BlsFpSub.X86_64.PoolOutside u := by
    intro i j
    rw [tableAddr, dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_outside_delta _ (scratch_valid s b)
    intro hit
    exact b.stackPool _ ⟨scratch_inside s b _ hit, caller_region_contains_offset _ b.poolValid _
      (by have hi := i.isLt; have hj := j.isLt; change 8*i.val+j.val < 48; omega)⟩
  have linkOutside (j : Fin 8) : 48 ≤ (u.regs.get .rsp + BitVec.ofNat 64 j.val - u.regs.get .rdi).toNat := by
    rw [stk, dst]
    exact caller_outside_delta _ (scratch_valid s b) _
      (clean_nested s b _ (caller_region_contains_offset _ (nested_valid s b) _ j.isLt))
  have linkWord := called_return site s.rip (subArgs s)
  obtain ⟨written, active, returned, sp⟩ :=
    subtract_leaf u live table apart linkOutside (linkWord.symm ▸ b.links site)
  have lo : readWords (spill s) (input s) = readWords (byteView s.mem) (input s) := by
    simpa only [BitVec.add_zero] using original s b _ (spill_preserves s b) 0 (by decide)
  have hi := original s b _ (spill_preserves s b) 48 (by decide)
  refine ⟨?_, returned.trans linkWord, ?_, active, ?_, ?_⟩
  · unfold afterSub
    change byteView (execute Crypto.BlsFpSub.X86_64.program u).mem = _
    rw [written, mem, dst, lhs, rhs, lo, hi]
    rfl
  · rw [afterSub, sp, stk, nested_addr, BitVec.sub_add_cancel]
  · exact (Crypto.BlsFp2Sub.X86_64.callee_keeps u live .rbx (by decide) (by decide)).trans
      ((called_register site s.rip _ _ (by decide)).trans p.savedDst)
  · exact (Crypto.BlsFp2Sub.X86_64.callee_keeps u live .rbp (by decide) (by decide)).trans
      ((called_register site s.rip _ _ (by decide)).trans p.savedSrc)

structure Added (s : Cpu) : Prop where
  memory : byteView (afterAdd s).mem = afterSum s
  pc : (afterAdd s).rip = s.rip + 54#64
  rsp : (afterAdd s).regs.get .rsp = temporary s
  live : (afterAdd s).ms = none
  savedDst : (afterAdd s).regs.get .rbx = output s

set_option maxHeartbeats 4800000 in
theorem add_effect (s : Cpu) (b : Boundary s) (f : Subtracted s) : Added s := by
  have p : SumArgs (afterSub s) (addArgs s) := sum_args _ f.live
  let site := CallSite.sum
  let u := addEntry s
  have dst : u.regs.get .rdi = output s + 48#64 :=
    (called_register site s.rip _ _ (by decide)).trans (p.target.trans (congrArg (· + 48#64) f.savedDst))
  have lhs : u.regs.get .rsi = input s := (called_register site s.rip _ _ (by decide)).trans (p.left.trans f.savedSrc)
  have rhs : u.regs.get .rdx = input s + 48#64 :=
    (called_register site s.rip _ _ (by decide)).trans (p.right.trans (congrArg (· + 48#64) f.savedSrc))
  have stk : u.regs.get .rsp = (nestedLink s).base := by
    change (site.entered s.rip (addArgs s)).regs.get .rsp = _
    rw [CallSite.entered, Regs.get_set_same, p.rsp, f.rsp, nested_addr]
  have mem : byteView u.mem = beforeSum s := by
    change byteView (site.entered s.rip (addArgs s)).mem = _
    rw [CallSite.entered, byteView_write64, p.mem, f.memory, p.rsp, f.rsp, beforeSum, nested_addr]
  have live : u.ms = none := p.live
  have tableAddr : Crypto.BlsFpAdd.X86_64.constantAddr u = (pool s).base := by
    unfold Crypto.BlsFpAdd.X86_64.constantAddr pool
    change (s.rip + BitVec.ofInt 64 x86AddDelta) + BitVec.ofNat 64 Crypto.BlsFpAdd.x86ModulusOffset =
      (s.rip + BitVec.ofInt 64 x86SubDelta) + BitVec.ofNat 64 Crypto.BlsFpSub.x86ModulusOffset
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have lo : readWords (beforeSum s) (input s) = readWords (byteView s.mem) (input s) := by
    simpa only [BitVec.add_zero] using original s b _ (before_sum_preserves s b) 0 (by decide)
  have hi := original s b _ (before_sum_preserves s b) 48 (by decide)
  have leftInput : readWords (byteView u.mem) (u.regs.get .rsi) = (readCoefficients (byteView s.mem) (input s)).c0 := by
    rw [mem, lhs, lo]
    rfl
  have rightInput : readWords (byteView u.mem) (u.regs.get .rdx) = (readCoefficients (byteView s.mem) (input s)).c1 := by
    rw [mem, rhs, hi]
    rfl
  have highValid : (field (output s + 48#64)).Valid :=
    slice_valid (whole (output s)) 48 48 b.outputValid (by change 48+48 ≤ 96; decide) (by decide)
  have highInside (addr : Val) (h : (field (output s + 48#64)).Contains addr) : (whole (output s)).Contains addr :=
    slice_inside (whole (output s)) 48 48 b.outputValid (by change 48+48 ≤ 96; decide) (by decide) addr h
  have linkWord := called_return site s.rip (addArgs s)
  have bound : Crypto.BlsFpAdd.X86_64.Boundary u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, linkWord.symm ▸ b.links site⟩
    · rw [words_view, leftInput]; exact b.canonicalInput.1
    · rw [words_view, rightInput]; exact b.canonicalInput.2
    · rw [words_view, mem, tableAddr]; exact original_pool s b _ (before_sum_preserves s b)
    · intro i
      rw [tableAddr, dst]
      exact caller_outside_delta _ highValid _ (fun hit =>
        b.outputPool _ ⟨highInside _ hit, caller_region_contains_offset _ b.poolValid _ i.isLt⟩)
    · intro i
      rw [stk, dst]
      exact caller_outside_delta _ highValid _ (fun hit => b.stackOutput _
        ⟨nested_inside s b _ (caller_region_contains_offset _ (nested_valid s b) _ i.isLt), highInside _ hit⟩)
  obtain ⟨written, active, returned, sp⟩ := Crypto.BlsFpAdd.X86_64.serial u live bound
  refine ⟨?_, returned.trans linkWord, ?_, active, ?_⟩
  · unfold afterAdd
    change byteView (execute Crypto.BlsFpAdd.X86_64.code u).mem = _
    rw [written]
    simp only [words_view]
    change writeWords (writeWords (byteView u.mem) (u.regs.get .rdi)
      (Crypto.BlsFpSub.addLimbs (readWords (byteView u.mem) (u.regs.get .rsi)) (readWords (byteView u.mem) (u.regs.get .rdx))).1)
      (u.regs.get .rdi) (Crypto.BlsFpAdd.addResidues (readWords (byteView u.mem) (u.regs.get .rsi)) (readWords (byteView u.mem) (u.regs.get .rdx))) = _
    rw [dst, leftInput, rightInput, mem]
    rfl
  · rw [afterAdd, sp, stk, nested_addr, BitVec.sub_add_cancel]
  · have kept : (addArgs s).regs.get .rbx = (afterSub s).regs.get .rbx := by
      unfold addArgs
      simp only [beforeAdd, execute, List.foldl_cons, List.foldl_nil]
      simp (config := {decide := true}) [Crypto.BlsFp2Neg.X86_64.lea_reg, f.live, Regs.get_set_ne]
    exact (Crypto.BlsFp2Add.X86_64.callee_keeps u live .rbx (by decide) (by decide)).trans
      ((called_register site s.rip _ _ (by decide)).trans (kept.trans f.savedDst))

end Crypto.BlsFp2MulNr.X86_64
