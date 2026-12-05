import Proofs.BlsFp12CyclotomicSquare.X86Multiply

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

theorem short_link_valid {base : Val} (c : Invocation base) : (childLink c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 312 + 8 ≤ 1144; decide) (by decide)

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

theorem short_pool_inside {base : Val} (c : Invocation base) (p : Val) :
    (shortPool c.cpu).Contains p → (pool c.cpu).Contains p :=
  slice_inside _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide) p

theorem fp2_outside_child {base : Val} (c : Invocation base) (a : Operand) :
    (layout c.cpu).child.Disjoint (fp2Region (a.address (layout c.cpu))) :=
  a.apart_child (valid_layout c)

theorem destination_outside_child {base : Val} (c : Invocation base) (d : Destination) :
    (layout c.cpu).child.Disjoint (fp2Region (d.address (layout c.cpu))) :=
  d.apart_child (valid_layout c)

structure ShortRegions (start curr : Cpu) (site : Site) (n : Nat) : Prop where
  dest : (⟨curr.regs.get .rdi, 96⟩ : Region) = fp2Region (site.destination.address (layout start))
  left : (⟨curr.regs.get .rsi, 96⟩ : Region) =
    fp2Region (site.operation.first.address (layout start))
  right : ∀ b, site.operation.second = some b →
    (⟨curr.regs.get .rdx, 96⟩ : Region) = fp2Region (b.address (layout start))
  stack : (⟨curr.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) = shortFrame start n
  link : (⟨curr.regs.get .rsp, 8⟩ : Region) = childLink start

theorem short_regions {base : Val} (c : Invocation base) {curr : Cpu} {site : Site} (go : Located c.cpu curr site) (n : Nat) (small : n ≤ 312) :
    ShortRegions c.cpu curr site n := by
  refine ⟨?_, ?_, ?_, short_frame go.stack n small, child_link_eq c go.stack⟩
  · rw [go.output]; rfl
  · rw [go.first]; rfl
  · intro b placement; rw [go.second b placement]; rfl

theorem shortFrame_link {base : Val} (c : Invocation base) (n : Nat) (small : n ≤ 312)
    (positive : 0 < n) : (shortFrame c.cpu n).Disjoint (childLink c.cpu) :=
  slices_disjoint _ _ _ _ _ c.stackValid (by omega) (by change 312+8 ≤ 1144; decide) positive (by decide)

theorem child_slot_borrow {base : Val} (c : Invocation base) (p : Val) (held : (childLink c.cpu).Contains p) :
    (stack c.cpu).Contains p := child_inside c p (child_link_inside c p held)

end Crypto.BlsFp12CyclotomicSquare.X86_64
