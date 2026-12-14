import Proofs.BlsFp2Sqrt.X86Linked
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFp2Sqrt.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFp2Square.X86_64 (CanRead CanWrite)
open Crypto.BlsFpMul.X86_64 (Readable)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

variable [build : SqrtBuild]

private def codeMember (base p : Val) : Prop := ∃ i, (codeArea base i).Contains p

private def restrict {base : Val} (c : Resources base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ codeMember base p⟩

theorem resources_code_held {base : Val} (c : Resources base) (i : Image) (j : Nat)
    (fits : j < byteLength (codeBytes i)) :
    codeMember base (codeBase base i + BitVec.ofNat 64 j) :=
  ⟨i, caller_region_contains_offset _ (c.codeValid i) j fits⟩

def clipped {base : Val} (c : Resources base) : Invocation base := by
  have read (r : Region) (held : ∀ p, r.Contains p → (scope base c.cpu).protected p)
      (h : CanRead r c.authority) : CanRead r (restrict c) := fun p hp =>
    ⟨(h p hp).1, (h p hp).2, held p hp⟩
  have write (r : Region) (held : ∀ p, r.Contains p → (scope base c.cpu).exclusive p)
      (h : CanWrite r c.authority) : CanWrite r (restrict c) := fun p hp =>
    ⟨(h p hp).1, (h p hp).2, held p hp⟩
  have constant (r : Region) (inside : ∀ p, r.Contains p → constants base p)
      (h : Readable r c.authority) : Readable r (restrict c) :=
    ⟨h.extent, read r (fun p h => .inl (.inr (.inl (inside p h)))) h.read⟩
  have execute (i : Image) (j : Nat) (fits : j < byteLength (codeBytes i)) :
      canonical (codeBase base i + BitVec.ofNat 64 j) = true ∧
        (restrict c).executable (codeBase base i + BitVec.ofNat 64 j) :=
    ⟨(c.executeCode i j fits).1, (c.executeCode i j fits).2, resources_code_held c i j fits⟩
  refine { c with
    authority := restrict c
    executeCode := execute
    input := ⟨c.input.extent, read _ (fun p h => .inl (.inr (.inr (.inr ⟨h, fun w => c.outputInput p ⟨w, h⟩⟩)))) c.input.read⟩
    returnSlot := ⟨c.returnSlot.extent, read _ (fun _ h => .inl (.inr (.inr (.inl h)))) c.returnSlot.read⟩
    stackRead := read _ (fun _ h => .inr (.inl h)) c.stackRead
    stackWrite := write _ (fun _ h => .inl h) c.stackWrite
    exponent := constant _ (fun _ h => .inl h) c.exponent
    half := constant _ (fun _ h => .inr (.inl h)) c.half
    inverseLiteral := constant _ (fun _ h => .inr (.inr (.inl h))) c.inverseLiteral
    one := constant _ (fun _ h => .inr (.inr (.inr (.inl h)))) c.one
    pool := constant _ (fun _ h => .inr (.inr (.inr (.inr (.inl h))))) c.pool
    addLiteral := constant _ (fun _ h => .inr (.inr (.inr (.inr (.inr h))))) c.addLiteral
    outputWrite := fun ok => write _ (fun _ h => .inr h) (c.outputWrite ok)
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
    codeRights := fun i => ⟨execute i, fun p x w => c.exclusiveShared p w.2 (.inl x.2)⟩ }

theorem clipped_subset {base : Val} (c : Resources base) :
    Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem widen_serial {base : Val} {a b : Authority} {s t : Cpu}
    {events : List Crypto.X86_64.Event}
    (subset : Subset a b) (actual : LinkedReplay (family base) a s events t) :
    LinkedReplay (family base) b s events t := by
  induction actual with
  | nil => exact .nil _
  | step live fetched shaped observed grants _ ih =>
    exact .step live fetched shaped observed (permits_weaken subset grants) ih

theorem widen_schedule {base : Val} {borrow : BorrowScope}
    {a b : Authority} {env : Crypto.X86_64.Environment borrow} {tick : Nat}
    {s t : Cpu} {events : List Crypto.X86_64.Event}
    (subset : Subset a b) (actual : LinkedSchedule (family base) a env tick s events t) :
    LinkedSchedule (family base) b env tick s events t := by
  induction actual with
  | nil => exact .nil _ _
  | step live fetched shaped observed grants _ ih =>
    exact .step live fetched shaped observed (permits_weaken subset grants) ih

end Crypto.BlsFp2Sqrt.X86_64
