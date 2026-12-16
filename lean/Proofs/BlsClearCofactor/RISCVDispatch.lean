import Proofs.BlsClearCofactor.RISCVArithmeticPair
import Proofs.BlsClearCofactor.RISCVSignedPair
import Proofs.BlsClearCofactor.RISCVNegPair
import Proofs.BlsClearCofactor.RISCVPsiPair
import Proofs.BlsClearCofactor.RISCVPsi2Pair

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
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

variable {other : CPU} {k : Callee}
theorem paired (w : Start entry s) (v : Start other t)
    (pc : entry.pc = other.pc) (a : Request entry k s) (b : Request other k t)
    (same : Public k s t) :
    ∃ e, e.length ≤ bound k ∧ Completed w k e ∧ Completed v k e := by
  cases entry;cases other
  simp only at pc
  cases pc
  cases k with
  | signed =>
    obtain ⟨x,rfl,l⟩ := a
    obtain ⟨y,rfl,r⟩ := b
    exact signed_pair x y w v rfl rfl l r same
  | add =>
    obtain ⟨x,rfl,l⟩ := a
    obtain ⟨y,rfl,r⟩ := b
    exact add_pair x y w v rfl rfl l r same
  | neg =>
    obtain ⟨x,rfl,l⟩ := a
    obtain ⟨y,rfl,r⟩ := b
    exact neg_pair x y w v rfl rfl l r same
  | double =>
    obtain ⟨x,rfl,l⟩ := a
    obtain ⟨y,rfl,r⟩ := b
    exact double_pair x y w v rfl rfl l r same
  | psi =>
    obtain ⟨x,rfl,l⟩ := a
    obtain ⟨y,rfl,r⟩ := b
    exact psi_pair x y w v l r same
  | psi2 =>
    obtain ⟨x,rfl,l⟩ := a
    obtain ⟨y,rfl,r⟩ := b
    exact psi2_pair x y w v l r same
def budget : Nat → Nat
  | 0 => start.length
  | n+1 => if h : n < 12 then
      budget n + (block ⟨n,h⟩).length + bound (op ⟨n,h⟩).callee
    else budget n

def stepsBound := budget 12 + finish.length

theorem budget_succ (n : Site) : budget (n.val+1) =
    budget n.val + (block n).length + bound (op n).callee := by
  rw [budget,dif_pos n.isLt]

#print axioms paired
end Crypto.BlsClearCofactor.RISCV64
