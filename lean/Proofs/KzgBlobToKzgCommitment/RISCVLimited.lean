import Proofs.KzgBlobToKzgCommitment.RISCVAdmission
import Proofs.KzgBlobToKzgCommitment.Shield
import Proofs.KzgG1Lincomb.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU Addr)

variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat}
    {c : Invocation rom base s n}


open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp6Mul.RISCV64 (view_register view_mem)

def loan (_ : Invocation rom base s n) := shield (scope rom base s n) (localFrame s)
noncomputable def limited (c : Invocation rom base s n) (u : CPU) :=
  Crypto.BlsFp6Mul.RISCV64.view (loan c) u

theorem loan_route (h : AtCall c u) : Delegated (scope rom base s n) (loan c) :=
  shield_route (fun p hp => .inl (h.parent.local_inside p hp))

theorem limited_req (a : LincombArgs base s u n) (c : Invocation rom base s n) :
    (nested (limited c u)).req = (buffers s n).combination := by
  change G1Lincomb.RISCV64.request (limited c u) 4096 168232 = _
  simpa only [limited,G1Lincomb.RISCV64.request,view_register] using a.request

theorem limited_read (h : AtCall c u) (p : Address) (hp : (scope rom base s n).protected p) :
    (limited c u).mem.canRead p 1 = true :=
  restrict_byte_read (shield_read hp) (h.read p hp)

theorem limited_write (h : AtCall c u) (p : Address)
    (hp : (buffers s n).combination.writable p ∨ (G1Lincomb.RISCV64.layoutAt u).area.Contains p) :
    (limited c u).mem.canWrite p 1 = true := by
  have own := h.combination_write p hp
  refine restrict_byte_write (sc := loan c) ⟨own,?_⟩ (h.write p own)
  intro hit
  rcases hp with a | a
  · exact c.mapping.stackStorage p ⟨h.parent.local_inside p hit,h.ready.combination_writes p a⟩
  · exact h.combination_separate p ⟨a,hit⟩

def LinearImage (c : Invocation rom base s n) : Prop :=
  ∀ u, SameImage rom base s u → u.pc = lincombBase base →
    G1Lincomb.RISCV64.CombinationImage rom (nested (limited c u))

-- As in Proofs.RISCV64.Caller, jalr clears an already zero low bit.
private theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

theorem admit_limited (h : AtCall c u) (a : LincombArgs base s u n)
    (image : LinearImage c)
    (inputs : (buffers s n).combination.Inputs (G1Lincomb.RISCV64.view (limited c u))) :
    G1Lincomb.RISCV64.Admission rom (nested (limited c u)) := by
  have load := image u h.fixed a.pc
  have eq : (nested (limited c u)).req = (buffers s n).combination := limited_req a c
  refine ⟨⟨?_,load.code,load.exec,?_,?_⟩,?_,trivial,?_,?_⟩
  · rw [eq]
    exact h.enough.toLayout
  · intro p hp
    rw [eq] at hp
    exact limited_read h p (h.combination_read p hp)
  · intro p hp
    rw [eq] at hp
    exact limited_write h p hp
  · rw [eq]
    exact inputs

  · constructor
    exact aligned_return _ h.link
  · refine ⟨?_,load.zero,load.alignedZero,load.loaded,?_,load.imageCanonical,load.imageAdd⟩
    · rw [eq]
      exact h.immutable
    · intro p hp
      exact limited_read h p (.inl (.inr (.inr ⟨_,(.inr (.inr (.inr (.inr (.inr load.zero))))),hp⟩)))

#print axioms admit_limited
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
