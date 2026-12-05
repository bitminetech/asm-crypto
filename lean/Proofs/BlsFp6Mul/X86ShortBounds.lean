import Proofs.BlsFp6Mul.X86Multiply

namespace Crypto.BlsFp6Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def shortFrame (s : Cpu) (n : Nat) : Region := slice (stack s) (312-n) n
def shortPool (s : Cpu) : Region := slice (pool s) 0 48

theorem short_frame {start curr : Cpu} (sp : curr.regs.get .rsp = (layout start).work - 8#64)
    (n : Nat) (small : n ≤ 312) :
    (⟨curr.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) = shortFrame start n := by
  rw [sp]
  change (⟨start.regs.get .rsp - 824#64 - 8#64 - BitVec.ofNat 64 n, n⟩ : Region) =
    ⟨start.regs.get .rsp - 1144#64 + BitVec.ofNat 64 (312-n), n⟩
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
  slice_valid _ _ _ c.stackValid (by change _ ≤ 1144; omega) positive

theorem short_inside {base : Val} (c : Invocation base) (n : Nat) (small : n ≤ 312) (positive : 0 < n) (p : Val) :
    (shortFrame c.cpu n).Contains p → (layout c.cpu).child.Contains p := by
  have s : slice (layout c.cpu).child (312-n) n = shortFrame c.cpu n := by
    rw [child_slice]
    simp [slice, shortFrame]
  rw [← s]
  have childValid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 320 ≤ 1144; decide) (by decide)
  exact slice_inside _ _ _ childValid (by change _ ≤ 320; omega) positive p

theorem short_link {start curr : Cpu} (sp : curr.regs.get .rsp = (layout start).work - 8#64) :
    (⟨curr.regs.get .rsp, 8⟩ : Region) = child_link start := by
  rw [sp]
  change (⟨start.regs.get .rsp - 824#64 - 8#64, 8⟩ : Region) =
    ⟨start.regs.get .rsp - 1144#64 + 312#64, 8⟩
  congr 1
  bv_omega

theorem short_link_inside {base : Val} (c : Invocation base) (p : Val) :
    (child_link c.cpu).Contains p → (layout c.cpu).child.Contains p := by
  have eq : slice (layout c.cpu).child 312 8 = child_link c.cpu := by
    rw [child_slice]
    simp [slice, child_link]
  rw [← eq]
  have valid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 320 ≤ 1144; decide) (by decide)
  exact slice_inside _ _ _ valid (by change 312+8 ≤ 320; decide) (by decide) p

theorem short_pool_inside {base : Val} (c : Invocation base) (p : Val) :
    (shortPool c.cpu).Contains p → (pool c.cpu).Contains p :=
  slice_inside _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide) p

theorem fp2_outside_child {base : Val} (c : Invocation base) (a : Operand) :
    (layout c.cpu).child.Disjoint (fp2Region (a.resolve (layout c.cpu))) := by
  intro p ⟨inner, op⟩
  have par := operand_inside (valid_layout c) a p op
  cases a
  · exact (valid_layout c).childLeft p ⟨inner, par⟩
  · exact (valid_layout c).childRight p ⟨inner, par⟩
  · exact (valid_layout c).childWork p ⟨inner, par⟩

structure ShortRegions (start curr : Cpu) (site : Site) (n : Nat) : Prop where
  dest : (⟨curr.regs.get .rdi, 96⟩ : Region) = fp2Region (workAddress (layout start) site.output)
  left : (⟨curr.regs.get .rsi, 96⟩ : Region) =
    fp2Region ((Operation.firstArg site.operation).resolve (layout start))
  right : ∀ b, Operation.secondArg site.operation = some b →
    (⟨curr.regs.get .rdx, 96⟩ : Region) = fp2Region (b.resolve (layout start))
  stack : (⟨curr.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) = shortFrame start n
  link : (⟨curr.regs.get .rsp, 8⟩ : Region) = child_link start

theorem short_regions {start curr : Cpu} {site : Site} (go : Located start curr site) (n : Nat) (small : n ≤ 312) :
    ShortRegions start curr site n := by
  refine ⟨?_, ?_, ?_, short_frame go.stack n small, short_link go.stack⟩
  · rw [go.output]; rfl
  · rw [go.first]; rfl
  · intro b placement; rw [go.second b placement]; rfl

theorem shortFrame_link {base : Val} (c : Invocation base) (n : Nat) (small : n ≤ 312)
    (positive : 0 < n) : (shortFrame c.cpu n).Disjoint (child_link c.cpu) :=
  slices_disjoint _ _ _ _ _ c.stackValid (by omega) (by change 312+8 ≤ 1144; decide) positive (by decide)

theorem child_slot_borrow {base : Val} (c : Invocation base) (p : Val) (held : (child_link c.cpu).Contains p) :
    (stack c.cpu).Contains p := child_inside c p (short_link_inside c p held)

end Crypto.BlsFp6Mul.X86_64
