import Proofs.BlsG2InSubgroup.RISCVAddResources
import Proofs.BlsG2InSubgroup.RISCVDoubleResources
import Proofs.BlsG2InSubgroup.RISCVSignedResources
import Proofs.BlsG2InSubgroup.RISCVNegResources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

def Args (l : Locations) (s : CPU) (o : BlsG2InSubgroup.Op) :=
  Arguments l (s.reg 10) (s.reg 11) (s.reg 12) o

def Request (entry : CPU) : Callee → CPU → Prop
  | .signed, s => ∃ c : BlsG2MulNegX.RISCV64.Resources (target entry.pc .signed),
      c.cpu = s ∧ Included (BlsG2MulNegX.RISCV64.scopeAt s) (scopeAt entry)
  | .add, s => ∃ c : BlsG2Add.RISCV64.Caller (target entry.pc .add),
      c.cpu = s ∧ Included (BlsG2Add.RISCV64.scopeAt s) (scopeAt entry)
  | .double, s => ∃ c : BlsG2Double.RISCV64.Caller (target entry.pc .double),
      c.cpu = s ∧ Included (BlsG2Double.RISCV64.scopeAt s) (scopeAt entry)
  | .neg, s => ∃ c : BlsG2Neg.RISCV64.AmbientInvocation (target entry.pc .neg),
      c.cpu = s ∧ Included (BlsG2Neg.RISCV64.scope (target entry.pc .neg) s) (scopeAt entry)
  | .psi, s => ∃ c : BlsPsi.RISCV64.Caller (target entry.pc .psi),
      c.cpu = s ∧ Included (BlsPsi.RISCV64.scope (target entry.pc .psi) s) (scopeAt entry)
  | .psi2, s => ∃ c : BlsPsi2.RISCV64.Caller (target entry.pc .psi2),
      c.cpu = s ∧ Included (BlsPsi2.RISCV64.scope (target entry.pc .psi2) s) (scopeAt entry)

variable {c : Resources base} {n : Site}
theorem request (h : Nested c s (op n).callee) (a : Args (loc c.cpu) s (op n))
    (tr : Tracks (loc c.cpu) (inputPoint c.cpu) n.val s.mem) :
    Request c.cpu (op n).callee s := by
  have x := tr.src (n := n)
  have legal := (checked n).1
  cases eq : op n with
  | signed i j k =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    obtain ⟨⟨⟨⟨ab,ad⟩,bd⟩,bp⟩,dp⟩ := legal
    have slots : i ≠ .result ∧ j ≠ .result ∧ k ≠ .result := by
      rcases n with ⟨_ | _ | _ | n,lt⟩
      · simp [op,plan] at eq
        rcases eq with ⟨rfl,rfl,rfl⟩
        decide
      · simp [op,plan] at eq
      · simp [op,plan] at eq
      · omega
    exact ⟨signedResources h a.1 a.2.1 a.2.2 ab ad bd bp dp slots.1 slots.2.1 slots.2.2 x,rfl,signed_included h a.1 a.2.1 a.2.2 bp dp⟩
  | add i j k =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨addResources h a.1 a.2.1 a.2.2 legal.1.1 legal.1.2 legal.2 x (tr.right eq),rfl,add_included h a.1 a.2.1 a.2.2 legal.2⟩
  | psi2 i =>
    rw [eq] at a h x legal
    simp only [Op.legal,bne_iff_ne] at legal
    exact ⟨psi2Resources h a legal x,rfl,psi2_included h a legal⟩
  | psi i j =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨psiResources h a.1 a.2 legal.1 legal.2 x,rfl,psi_included h a.1 a.2 legal.1 legal.2⟩
  | double i j =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨doubleResources h a.1 a.2 legal.1 legal.2 x,rfl,double_included h a.1 a.2 legal.2⟩
  | neg i j =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨negResources h a.1 a.2 legal.1 legal.2 x,rfl,neg_included h a.1 a.2 legal.2⟩

#print axioms request

end Crypto.BlsG2InSubgroup.RISCV64
