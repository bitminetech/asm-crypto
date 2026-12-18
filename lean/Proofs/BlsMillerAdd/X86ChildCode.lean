import Proofs.BlsMillerAdd.X86ChildBounds

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2100000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Add (x86Calls x86DoubleDelta)
open Crypto.BlsG2Add.X86_64 (resume selectedInstructions child_location)
open Crypto.BlsMiller (Layout)
open Crypto.X86_64.Linked (CodeAuthority)

variable [FeatureProfile] {start child : Cpu} {auth : Authority} {l : Layout} {own : Nat}

theorem SumSite.rights (a : SumSite start auth l own child) (i : BlsG2Add.X86_64.Image) :
    CodeAuthority i.bytes (i.addr child) auth := by
  rw [address_eq a.pc]
  exact a.ctx.codeRights (.sum rfl i)

theorem SumSite.entry_valid (a : SumSite start auth l own child) (i : BlsG2Double.X86_64.Image)
    (pos : 0 < byteLength i.bytes) :
    X86.canonical (i.addr (BlsG2Add.X86_64.doubleAnchor child)) = true := by
  have v := ((a.rights (.child i)).code 0 pos).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at v
  exact v

theorem SumSite.callee (a : SumSite start auth l own child) (c : BlsG2Double.Callee) :
    X86.canonical (child.rip + BitVec.ofInt 64 (BlsG2Add.X86_64.delta c)) = true := by
  change X86.canonical (BlsG2Add.X86_64.anchor child c).rip = true
  rw [← child_location]
  cases c
  case add =>
    apply a.entry_valid (.addition .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _
  case sub =>
    apply a.entry_valid (.subtract .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _
  case mul =>
    apply a.entry_valid (.multiply .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _
  case square =>
    apply a.entry_valid (.square .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _

theorem sum_length : 1260 < byteLength selectedInstructions := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

omit [FeatureProfile] in
theorem sum_offsets : ∀ off ∈ x86Calls, off + 5 ≤ 1260 := by decide +kernel

theorem SumSite.double_valid (a : SumSite start auth l own child) :
    X86.canonical (child.rip + BitVec.ofInt 64 x86DoubleDelta) = true := by
  apply a.entry_valid .wrapper
  cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _

theorem SumSite.resume_valid (a : SumSite start auth l own child) (off : Nat) (h : off ∈ x86Calls) :
    X86.canonical (resume child.rip off) = true :=
  ((a.rights .wrapper).code (off+5) (Nat.lt_of_le_of_lt (sum_offsets off h) sum_length)).1

#print axioms SumSite.rights
#print axioms SumSite.entry_valid
#print axioms SumSite.callee
#print axioms sum_length
#print axioms sum_offsets
#print axioms SumSite.double_valid
#print axioms SumSite.resume_valid

end Crypto.BlsMillerAdd.X86_64
