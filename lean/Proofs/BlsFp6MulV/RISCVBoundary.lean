import Proofs.BlsFp6MulV.RISCVFragments
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsFp6MulV.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Neg (fullRegion fp2Region readFp2 readFp6 fp2_bytes_agree)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

def stack (s : CPU) : Region := ⟨s.reg 2#5 - 368#64, 368⟩
def innerStack (s : CPU) : Region := slice (stack s) 0 160
def localResult (s : CPU) : Region := slice (stack s) 160 96
def frame (s : CPU) : Region := slice (stack s) 256 112

def table (s : CPU) : Region :=
  ⟨calleeAddr s + BitVec.ofInt 64 (Crypto.BlsFp2MulNr.riscvSubDelta + Crypto.BlsFpSub.riscvModulusOffset), 48⟩

structure Boundary (s : CPU) : Prop where
  evenPC : s.pc.toNat % 2 = 0
  evenReturn : (s.reg 1#5).toNat % 2 = 0
  stackValid : (stack s).Valid
  sourceValid : (fullRegion (input s)).Valid
  resultValid : (fullRegion (output s)).Valid
  tableValid : (table s).Valid
  shares : output s = input s ∨ (fullRegion (output s)).Disjoint (fullRegion (input s))
  stackSource : (stack s).Disjoint (fullRegion (input s))
  stackResult : (stack s).Disjoint (fullRegion (output s))
  stackTable : (stack s).Disjoint (table s)
  resultTable : (fullRegion (output s)).Disjoint (table s)
  canonical : (readFp6 s.mem (input s)).canonical
  modulus : readWords s.mem (table s).base = modulusWords

structure Permissions (start curr : CPU) : Prop where
  input : ReadWindow (fullRegion (RISCV64.input start)) curr.mem
  output : WriteWindow (fullRegion (RISCV64.output start)) curr.mem
  table : ReadWindow (table start) curr.mem
  stackRead : ReadWindow (stack start) curr.mem
  stackWrite : WriteWindow (stack start) curr.mem

theorem Path.keeps_permissions {start curr out : CPU} {events : List (List Access)} (path : Path start curr events out)
    (p : Permissions start curr) : Permissions start out :=
  ⟨fun off a h => path.keeps_grant _ (p.input off a h), fun off a h => path.keeps_grant _ (p.output off a h),
    fun off a h => path.keeps_grant _ (p.table off a h), fun off a h => path.keeps_grant _ (p.stackRead off a h),
    fun off a h => path.keeps_grant _ (p.stackWrite off a h)⟩

theorem local_base (s : CPU) : (localResult s).base = temporary s := by
  simp only [localResult, slice, stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -368#64 + 160#64 = -208#64 by decide]

theorem local_region (s : CPU) : localResult s = fp2Region (temporary s) := by
  change Region.mk (localResult s).base 96 = _
  rw [local_base]; rfl

theorem frame_base (s : CPU) : (frame s).base = frameAddress s := by
  simp only [frame, slice, stack, frameAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -368#64 + 256#64 = -112#64 by decide]

theorem child_stack (s : CPU) (p : Entered s) : Crypto.BlsFp2MulNr.RISCV64.stack (child s) = innerStack s := by
  unfold Crypto.BlsFp2MulNr.RISCV64.stack Crypto.BlsFp2MulNr.RISCV64.temporary
  rw [child_reg s 2#5 (by decide), p.stack]
  simp [temporary, stack, innerStack, slice, BitVec.sub_sub]

theorem child_source (s : CPU) (p : Entered s) :
    Crypto.BlsFp2MulNr.RISCV64.left (child s) = slice (fullRegion (input s)) 192 96 := by
  change Region.mk ((child s).reg 11#5) 96 = _
  rw [child_reg s 11#5 (by decide)]
  have addr : (entered s).reg 11#5 = input s + 192#64 := p.source
  rw [addr]; rfl

theorem child_result (s : CPU) (p : Entered s) :
    Crypto.BlsFp2MulNr.RISCV64.destination (child s) = localResult s := by
  change Region.mk ((child s).reg 10#5) 96 = _
  rw [child_reg s 10#5 (by decide)]
  have addr : (entered s).reg 10#5 = temporary s := p.target
  rw [addr, local_region]; rfl

theorem child_table (s : CPU) (p : Entered s) :
    Crypto.BlsFp2MulNr.RISCV64.constants (child s) = table s := by
  unfold Crypto.BlsFp2MulNr.RISCV64.constants Crypto.BlsFp2MulNr.RISCV64.CallSite.callee table
  rw [child_pc s p]
  simp only [BitVec.add_assoc]
  rfl

theorem kept_frame (s : CPU) (b : Boundary s) (addr : Addr) (outside : ¬(frame s).Contains addr) :
    (frameMemory s).cells addr = s.mem.cells addr := by
  have valid : (frame s).Valid :=
    slice_valid _ 256 112 b.stackValid (by change 256+112 ≤ 368; decide) (by decide)
  have distance := caller_outside_delta _ valid addr outside
  change 112 ≤ (addr - (frame s).base).toNat at distance
  rw [frame_base] at distance
  exact writeWords_outside _ _ _ 13 addr (by omega)

theorem even_add (a b : Addr) (h₁ : a.toNat % 2 = 0) (h₂ : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, h₁, h₂]

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] child entered

theorem child_inputs (s : CPU) (b : Boundary s) (p : Entered s) :
    Crypto.BlsFp2MulNr.RISCV64.readCoefficients (child s).mem (Crypto.BlsFp2MulNr.RISCV64.input (child s)) =
      (readFp6 s.mem (input s)).c2 := by
  have addr := congrArg Region.base (child_source s p)
  change (child s).reg 11#5 = input s + 192#64 at addr
  change readFp2 (child s).mem ((child s).reg 11#5) = readFp2 s.mem (input s + 192#64)
  rw [child_mem s p, addr]
  apply fp2_bytes_agree _ _ (slice_valid (fullRegion (input s)) 192 96 b.sourceValid
    (by change 192+96 ≤ 288; decide) (by decide))
  intro addr held
  exact kept_frame s b addr (fun h => b.stackSource addr
    ⟨slice_inside _ 256 112 b.stackValid (by change 256+112 ≤ 368; decide) (by decide) _ h,
      slice_inside _ 192 96 b.sourceValid (by change 192+96 ≤ 288; decide) (by decide) _ held⟩)

theorem nested_boundary (s : CPU) (b : Boundary s) (p : Entered s) : Crypto.BlsFp2MulNr.RISCV64.Boundary (child s) := by
  have inner (addr : Addr) := slice_inside (stack s) 0 160 b.stackValid (by change 0+160 ≤ 368; decide) (by decide) addr
  have scratch (addr : Addr) := slice_inside (stack s) 160 96 b.stackValid (by change 160+96 ≤ 368; decide) (by decide) addr
  have source (addr : Addr) := slice_inside (fullRegion (input s)) 192 96 b.sourceValid
    (by change 192+96 ≤ 288; decide) (by decide) addr
  constructor
  · rw [child_pc s p]
    exact even_add _ _ b.evenPC (by decide)
  · rw [child_link s p]
    exact even_add _ _ b.evenPC (by decide)
  · rw [child_stack s p]
    exact slice_valid _ 0 160 b.stackValid (by change 0+160 ≤ 368; decide) (by decide)
  · rw [child_source s p]
    exact slice_valid _ 192 96 b.sourceValid (by change 192+96 ≤ 288; decide) (by decide)
  · rw [child_result s p]
    exact slice_valid _ 160 96 b.stackValid (by change 160+96 ≤ 368; decide) (by decide)
  · rw [child_table s p]; exact b.tableValid
  · rw [child_stack s p, child_source s p]
    exact fun addr h => b.stackSource addr ⟨inner addr h.1, source addr h.2⟩
  · rw [child_stack s p, child_result s p]
    exact slices_disjoint (stack s) 0 160 160 96 b.stackValid (by decide)
      (by change 160+96 ≤ 368; decide) (by decide) (by decide)
  · rw [child_stack s p, child_table s p]
    exact fun addr h => b.stackTable addr ⟨inner addr h.1,h.2⟩
  · rw [child_result s p, child_table s p]
    exact fun addr h => b.stackTable addr ⟨scratch addr h.1,h.2⟩
  · rw [child_inputs s b p]; exact b.canonical.2.2
  · rw [child_mem s p, child_table s p]
    apply Eq.trans (b := readWords s.mem (table s).base) _ b.modulus
    apply words_agree _ _ b.tableValid
    intro addr hit
    exact kept_frame s b addr (fun held => b.stackTable addr
      ⟨slice_inside _ 256 112 b.stackValid (by change 256+112 ≤ 368; decide) (by decide) _ held,hit⟩)

theorem nested_permissions (s : CPU) (p : Entered s) (allowed : Permissions s (child s)) :
    Crypto.BlsFp2MulNr.RISCV64.Permissions (child s) (child s) := by
  constructor
  · rw [child_source s p]
    intro off align fit
    change (Access.read (input s + 192#64 + BitVec.ofNat 64 off) .double).permitted _ = true
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 192 = 192#64 from rfl, ← BitVec.ofNat_add]
    exact allowed.input _ (by omega) (by change off+8 ≤ 96 at fit; change 192+off+8 ≤ 288; omega)
  · rw [child_table s p]; exact allowed.table
  · rw [child_result s p]
    intro off align fit
    change (Access.write ((stack s).base + 160#64 + BitVec.ofNat 64 off) .double).permitted _ = true
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 160 = 160#64 from rfl, ← BitVec.ofNat_add]
    exact allowed.stackWrite _ (by omega) (by change off+8 ≤ 96 at fit; change 160+off+8 ≤ 368; omega)
  · rw [child_stack s p]
    intro off align fit
    simpa only [innerStack, slice, BitVec.add_zero] using
      allowed.stackRead off align (by change off+8 ≤ 160 at fit; change off+8 ≤ 368; omega)
  · rw [child_stack s p]
    intro off align fit
    simpa only [innerStack, slice, BitVec.add_zero] using
      allowed.stackWrite off align (by change off+8 ≤ 160 at fit; change off+8 ≤ 368; omega)

end Crypto.BlsFp6MulV.RISCV64
