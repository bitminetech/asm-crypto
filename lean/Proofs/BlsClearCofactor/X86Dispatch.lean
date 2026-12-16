import Proofs.BlsClearCofactor.X86SignedResources
import Proofs.BlsClearCofactor.X86NegResources
import Proofs.BlsClearCofactor.X86AddResources
import Proofs.BlsClearCofactor.X86DoubleResources
import Proofs.BlsClearCofactor.X86PsiResources
import Proofs.BlsClearCofactor.X86Psi2Resources
import Proofs.BlsClearCofactor.X86ADXPsiResources
import Proofs.BlsClearCofactor.X86ADXPsi2Resources
import Proofs.BlsClearCofactor.X86ArithmeticPair
import Proofs.BlsClearCofactor.X86PsiPair
import Proofs.BlsClearCofactor.X86Psi2Pair
import Proofs.BlsClearCofactor.X86ADXPsiPair
import Proofs.BlsClearCofactor.X86ADXPsi2Pair

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsClearCofactor.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}


def Request (c : Resources base) (s : Cpu) : Callee → Prop
  | .signed => ∃ r : BlsG2MulNegX.X86_64.Resources (target base .signed),
      r.cpu = s ∧ r.authority = c.authority ∧
      Included (BlsG2MulNegX.X86_64.scopeAt (target base .signed) s) (scopeAt base c.cpu)
  | .neg => ∃ r : BlsG2Neg.X86_64.Invocation (target base .neg),
      r.cpu = s ∧ r.callerAuthority = c.authority ∧
      Included (BlsG2Neg.X86_64.scope (target base .neg) s) (scopeAt base c.cpu)
  | .add => ∃ r : BlsG2Add.X86_64.Resources (target base .add),
      r.cpu = s ∧ r.authority = c.authority ∧
      Included (BlsG2Add.X86_64.scopeAt (target base .add) s) (scopeAt base c.cpu)
  | .double => ∃ r : BlsG2Double.X86_64.Resources (target base .double),
      r.cpu = s ∧ r.authority = c.authority ∧
      Included (BlsG2Double.X86_64.scopeAt (target base .double) s) (scopeAt base c.cpu)
  | .psi => if hasADX then
      ∃ r : BlsPsi.X86_64.ADX.Caller (target base .psi),
        r.cpu = s ∧ r.authority = c.authority ∧
        Included (BlsPsi.X86_64.ADX.scope (target base .psi) s) (scopeAt base c.cpu)
    else
      ∃ r : BlsPsi.X86_64.Caller (target base .psi),
        r.cpu = s ∧ r.authority = c.authority ∧
        Included (BlsPsi.X86_64.scope (target base .psi) s) (scopeAt base c.cpu)
  | .psi2 => if hasADX then
      ∃ r : BlsPsi2.X86_64.ADX.Caller (target base .psi2),
        r.cpu = s ∧ r.authority = c.authority ∧
        Included (BlsPsi2.X86_64.ADX.scope (target base .psi2) s) (scopeAt base c.cpu)
    else
      ∃ r : BlsPsi2.X86_64.Caller (target base .psi2),
        r.cpu = s ∧ r.authority = c.authority ∧
        Included (BlsPsi2.X86_64.scope (target base .psi2) s) (scopeAt base c.cpu)
theorem request (h : Nested c s (op n).callee) (a : Args (loc c.cpu) s (op n))
    (tr : Tracks (loc c.cpu) (inputPoint c.cpu) n.val (byteView s.mem)) :
    Request c s (op n).callee := by
  have x := tr.src (n := n)
  have legal := (checked n).1
  cases eq : op n with
  | signed i j k =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    obtain ⟨⟨⟨⟨ab,ad⟩,bd⟩,bp⟩,dp⟩ := legal
    exact ⟨signedResources h a.1 a.2.1 a.2.2 ab ad bd bp dp x,rfl,rfl,signed_included h a.1 a.2.1 a.2.2 bp dp⟩
  | add i j k =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨addResources h a.1 a.2.1 a.2.2 legal.1.1 legal.1.2 legal.2 x (tr.right eq),rfl,rfl,add_included h a.1 a.2.1 a.2.2 legal.2⟩
  | psi2 i =>
    rw [eq] at a h x legal
    simp only [Op.legal,bne_iff_ne] at legal
    cases mode : hasADX with
    | false =>
      simp only [Request,mode,ite_true,Bool.false_eq_true,ite_false]
      exact ⟨psi2Resources mode h a legal x,rfl,rfl,psi2_included mode h a legal⟩
    | true =>
      simp only [Request,mode,ite_true,Bool.false_eq_true,ite_false]
      exact ⟨psi2ADXResources mode h a legal x,rfl,rfl,psi2ADX_included mode h a legal⟩
  | psi i j =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    cases mode : hasADX with
    | false =>
      simp only [Request,mode,ite_true,Bool.false_eq_true,ite_false]
      exact ⟨psiResources mode h a.1 a.2 legal.1 legal.2 x,rfl,rfl,psi_included mode h a.1 a.2 legal.1 legal.2⟩
    | true =>
      simp only [Request,mode,ite_true,Bool.false_eq_true,ite_false]
      exact ⟨psiADXResources mode h a.1 a.2 legal.1 legal.2 x,rfl,rfl,psiADX_included mode h a.1 a.2 legal.1 legal.2⟩
  | double i j =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨doubleResources h a.1 a.2 legal.1 legal.2 x,rfl,rfl,double_included h a.1 a.2 legal.2⟩
  | neg i j =>
    rw [eq] at a h x legal
    simp only [Op.legal,Bool.and_eq_true,bne_iff_ne] at legal
    exact ⟨negResources h a.1 a.2 legal.1 legal.2 x,rfl,rfl,neg_included h a.1 a.2 legal.2⟩


theorem paired (x : Request c s k) (y : Request d t k) (same : Public k s t) :
    ∃ l r e, e.length ≤ bound k ∧ Outcome base c.authority (scopeAt base c.cpu) k s l e ∧
      Outcome base d.authority (scopeAt base d.cpu) k t r e := by
  cases k with
  | signed =>
    obtain ⟨a,rfl,ha,sa⟩ := x
    obtain ⟨b,rfl,hb,sb⟩ := y
    rw [←ha,←hb]
    exact signed_pair a b sa sb same
  | neg =>
    obtain ⟨a,rfl,ha,sa⟩ := x
    obtain ⟨b,rfl,hb,sb⟩ := y
    rw [←ha,←hb]
    exact neg_pair a b sa sb same
  | add =>
    obtain ⟨a,rfl,ha,sa⟩ := x
    obtain ⟨b,rfl,hb,sb⟩ := y
    rw [←ha,←hb]
    exact add_pair a b sa sb same
  | double =>
    obtain ⟨a,rfl,ha,sa⟩ := x
    obtain ⟨b,rfl,hb,sb⟩ := y
    rw [←ha,←hb]
    exact double_pair a b sa sb same
  | psi =>
    cases mode : hasADX with
    | false =>
      simp only [Request,mode,ite_true,Bool.false_eq_true,ite_false] at x y
      obtain ⟨a,rfl,ha,sa⟩ := x
      obtain ⟨b,rfl,hb,sb⟩ := y
      rw [←ha,←hb]
      exact psi_pair mode a b sa sb same
    | true =>
      simp only [Request,mode,ite_true,Bool.false_eq_true,ite_false] at x y
      obtain ⟨a,rfl,ha,sa⟩ := x
      obtain ⟨b,rfl,hb,sb⟩ := y
      rw [←ha,←hb]
      exact psiADX_pair mode a b sa sb same
  | psi2 =>
    cases mode : hasADX with
    | false =>
      simp only [Request,mode,ite_true,Bool.false_eq_true,ite_false] at x y
      obtain ⟨a,rfl,ha,sa⟩ := x
      obtain ⟨b,rfl,hb,sb⟩ := y
      rw [←ha,←hb]
      exact psi2_pair mode a b sa sb same
    | true =>
      simp only [Request,mode,ite_true,Bool.false_eq_true,ite_false] at x y
      obtain ⟨a,rfl,ha,sa⟩ := x
      obtain ⟨b,rfl,hb,sb⟩ := y
      rw [←ha,←hb]
      exact psi2ADX_pair mode a b sa sb same

def budget : Nat → Nat
  | 0 => capture.length + savePointers.length
  | n+1 => if h : n < 12 then
      budget n + ((setup (op ⟨n,h⟩)).length + 1) + bound (op ⟨n,h⟩).callee
    else budget n

def stepsBound := budget 12 + finish.length

theorem budget_succ (n : Site) : budget (n.val+1) =
    budget n.val + ((setup (op n)).length + 1) + bound (op n).callee := by
  rw [budget,dif_pos n.isLt]

#print axioms paired
#print axioms request
end Crypto.BlsClearCofactor.X86_64
