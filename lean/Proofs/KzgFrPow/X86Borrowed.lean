import Proofs.KzgFrPow.X86Invocation

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event Environment)

def restrictAuthority (scope : BorrowScope) (a : Authority) : Authority where
  readable p := a.readable p ∧ scope.protected p
  writable p := a.writable p ∧ scope.exclusive p
  executable p := a.executable p ∧ scope.shared p

theorem restricted_scope (scope : BorrowScope) (a : Authority) : ScopedAuthority scope (restrictAuthority scope a) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2⟩

def Invocation.borrowed {base : Val} (c : Invocation base) : Invocation base := { c with
  authority := restrictAuthority (scope base c.cpu) c.authority
  codeAccess := fun r i h => ⟨(c.codeAccess r i h).1, (c.codeAccess r i h).2,
    .inl ⟨r, caller_region_contains_offset _ (c.codeExtent r) i h⟩⟩
  productAccess := fun i h => ⟨(c.productAccess i h).1, (c.productAccess i h).2,
    .inr (.inl (caller_region_contains_offset _ c.productExtent i h))⟩
  stackRead := fun p h => ⟨(c.stackRead p h).1, (c.stackRead p h).2, .inr (.inl h)⟩
  stackWrite := fun p h => ⟨(c.stackWrite p h).1, (c.stackWrite p h).2, .inl h⟩
  returnRead := fun p h => ⟨(c.returnRead p h).1, (c.returnRead p h).2, .inl (.inr (.inr (.inl h)))⟩
  inputRead := fun p h => ⟨(c.inputRead p h).1, (c.inputRead p h).2,
    .inl (.inr (.inr (.inr (.inr (.inr (.inr h))))))⟩
  outputWrite := fun p h => ⟨(c.outputWrite p h).1, (c.outputWrite p h).2, .inr h⟩
  oneRead := fun p h => ⟨(c.oneRead p h).1, (c.oneRead p h).2, .inl (.inr (.inr (.inr (.inl h))))⟩
  expRead := fun p h => ⟨(c.expRead p h).1, (c.expRead p h).2, .inl (.inr (.inr (.inr (.inr (.inl h)))))⟩
  poolRead := fun p h => ⟨(c.poolRead p h).1, (c.poolRead p h).2, .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))⟩
}

theorem Invocation.power_authority {base : Val} (c : Invocation base) :
    CodeAuthority Wrapper.power.bytes base c.borrowed.authority :=
  ⟨c.borrowed.codeAccess .power, fun p granted write => c.partition p write.2 granted.2⟩

theorem Invocation.product_authority {base : Val} (c : Invocation base) :
    CodeAuthority mulInstructions (multiplyAddress base) c.borrowed.authority :=
  ⟨c.borrowed.productAccess, fun p granted write => c.partition p write.2 granted.2⟩

private theorem widen_grant {a : Authority} {scope : BorrowScope} {s : Cpu} {i : Instr} {ds}
    (granted : PermittedAccesses (restrictAuthority scope a) s i ds) :
    PermittedAccesses a s i ds := by
  refine ⟨fun p h => ⟨(granted.1 p h).1, (granted.1 p h).2.1⟩, ?_⟩
  intro data seen p member
  have ok := granted.2 data seen p member
  cases bit : data.write <;> simp only [bit, Bool.false_eq_true, if_false, if_true, restrictAuthority] at ok ⊢
  all_goals exact ⟨ok.1, ok.2.1⟩

theorem LinkedSchedule.restore_authority {a : Authority} {base : Val} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s t : Cpu} {events : List Event}
    (path : LinkedSchedule base (restrictAuthority scope a) env tick s events t) :
    LinkedSchedule base a env tick s events t := by
  induction path with
  | nil => exact .nil _ _
  | step live fetched form grants path ih => exact .step live fetched form (widen_grant grants) ih

end Crypto.Kzg.FrPow.X86_64
