import Proofs.BlsFp2Inverse.X86Paired
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFp2Square.X86_64 (CanRead CanWrite)
open Crypto.BlsFpMul.X86_64 (Readable)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private def restrict {fast : Bool} {base : Val} (c : Resources fast base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope fast base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope fast base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ codeMember fast base p⟩

theorem resources_code_held {fast : Bool} {base : Val} (c : Resources fast base) (i : Image) (j : Nat)
    (fits : j < byteLength (codeBytes fast i)) :
    codeMember fast base (codeBase fast base i + BitVec.ofNat 64 j) :=
  ⟨i, caller_region_contains_offset _ (c.codeValid i) j fits⟩

def clipped {fast : Bool} {base : Val} (c : Resources fast base) : Invocation fast base := by
  have read (r : Region) (held : ∀ p, r.Contains p → (scope fast base c.cpu).protected p)
      (h : CanRead r c.authority) : CanRead r (restrict c) := fun p hp =>
    ⟨(h p hp).1, (h p hp).2, held p hp⟩
  have write (r : Region) (held : ∀ p, r.Contains p → (scope fast base c.cpu).exclusive p)
      (h : CanWrite r c.authority) : CanWrite r (restrict c) := fun p hp =>
    ⟨(h p hp).1, (h p hp).2, held p hp⟩
  have constant (r : Region) (inside : ∀ p, r.Contains p → constants fast base p)
      (h : Readable r c.authority) : Readable r (restrict c) :=
    ⟨h.extent, read r (fun p h => .inl (.inr (.inl (inside p h)))) h.read⟩
  have execute (i : Image) (j : Nat) (fits : j < byteLength (codeBytes fast i)) :
      canonical (codeBase fast base i + BitVec.ofNat 64 j) = true ∧
        (restrict c).executable (codeBase fast base i + BitVec.ofNat 64 j) :=
    ⟨(c.executeCode i j fits).1, (c.executeCode i j fits).2, resources_code_held c i j fits⟩
  refine { c with
    authority := restrict c
    executeCode := execute
    readInput := read _ (fun _ h => .inl (.inr (.inr (.inr h)))) c.readInput
    readOutput := read _ (fun _ h => .inr (.inl h)) c.readOutput
    readStack := read _ (fun _ h => .inr (.inr h)) c.readStack
    writeStack := write _ (fun _ h => .inr h) c.writeStack
    readExponent := constant _ (fun _ h => .inl h) c.readExponent
    readOne := constant _ (fun _ h => .inr (.inl h)) c.readOne
    readPool := constant _ (fun _ h => .inr (.inr (.inl h))) c.readPool
    readAddPool := constant _ (fun _ h => .inr (.inr (.inr (.inl h)))) c.readAddPool
    readNegPool := constant _ (fun _ h => .inr (.inr (.inr (.inr h)))) c.readNegPool
    readLink := read _ (fun _ h => .inl (.inr (.inr (.inl h)))) c.readLink
    writeOutput := write _ (fun _ h => .inl h) c.writeOutput
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
    codeRights := fun i => ⟨execute i, fun p x w => c.noCodeWrite p w.2 x.2⟩ }

theorem clipped_subset {fast : Bool} {base : Val} (c : Resources fast base) :
    Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem widen_serial {fast : Bool} {base : Val} {a b : Authority} {s t : Cpu}
    {events : List Crypto.X86_64.Event}
    (subset : Subset a b) (actual : LinkedReplay (family fast base) a s events t) :
    LinkedReplay (family fast base) b s events t := by
  induction actual with
  | nil => exact .nil _
  | step live fetched shaped observed grants _ ih =>
    exact .step live fetched shaped observed (permits_weaken subset grants) ih

theorem widen_schedule {fast : Bool} {base : Val} {borrow : BorrowScope}
    {a b : Authority} {env : Crypto.X86_64.Environment borrow} {tick : Nat}
    {s t : Cpu} {events : List Crypto.X86_64.Event}
    (subset : Subset a b) (actual : LinkedSchedule (family fast base) a env tick s events t) :
    LinkedSchedule (family fast base) b env tick s events t := by
  induction actual with
  | nil => exact .nil _ _
  | step live fetched shaped observed grants _ ih =>
    exact .step live fetched shaped observed (permits_weaken subset grants) ih

end Crypto.BlsFp2Inverse.X86_64
