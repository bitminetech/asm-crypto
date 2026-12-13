import Proofs.BlsFp2MulStandard.X86Invocation
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFp2Mul (coeff_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def restrict {sha : Bool} {base : Val} (c : Resources sha base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (parameters sha c.cpu).protected p,
    fun p => c.authority.writable p ∧ (parameters sha c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ∃ id : ImageId, (imageRegion sha c.cpu id).Contains p⟩

def clipped {sha : Bool} {base : Val} (c : Resources sha base) : Invocation sha base := by
  have read (r : Region) (held : ∀ p, r.Contains p → (parameters sha c.cpu).protected p)
      (h : CanRead r c.authority) : CanRead r (restrict c) := fun p hp =>
    ⟨(h p hp).1, (h p hp).2, held p hp⟩
  have write (r : Region) (held : ∀ p, r.Contains p → (parameters sha c.cpu).exclusive p)
      (h : CanWrite r c.authority) : CanWrite r (restrict c) := fun p hp =>
    ⟨(h p hp).1, (h p hp).2, held p hp⟩
  refine { c with
    authority := restrict c
    executeCode := ?_
    readLeft := read _ (fun _ h => .inl (.inr (.inr (.inr (.inl h))))) c.readLeft
    readRight := read _ (fun _ h => .inl (.inr (.inr (.inr (.inr h))))) c.readRight
    readStack := read _ (fun _ h => .inr (.inr h)) c.readStack
    writeStack := write _ (fun _ h => .inr h) c.writeStack
    readPool := fun op => read _ (fun _ h => .inl (.inr (.inl ⟨op, h⟩))) (c.readPool op)
    readLink := read _ (fun _ h => .inl (.inr (.inr (.inl h)))) c.readLink
    writeOutput := write _ (fun _ h => .inl h) c.writeOutput
    scopeAuthority := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
    codeRights := ?_ }
  · intro id j fit
    obtain ⟨address, executable⟩ := c.executeCode id j fit
    exact ⟨address, executable, id, caller_region_contains_offset _ (c.codeValid id) _ fit⟩
  · intro id
    refine ⟨?_, ?_⟩
    · intro j fit
      obtain ⟨address, executable⟩ := c.executeCode id j fit
      exact ⟨address, executable, id, caller_region_contains_offset _ (c.codeValid id) _ fit⟩
    · intro p execute write
      obtain ⟨routine, code⟩ := execute.2
      rcases write.2 with out | stack
      · exact c.outputCode routine p ⟨out, code⟩
      · exact c.stackCode routine p ⟨stack, code⟩

theorem clipped_subset {sha : Bool} {base : Val} (c : Resources sha base) :
    Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem widen_serial {sha : Bool} {base : Val} {a b : Authority} {s t : Cpu} {e : List Crypto.X86_64.Event}
    (subset : Subset a b) (actual : LinkedReplay (family sha base) a s e t) :
    LinkedReplay (family sha base) b s e t := by
  induction actual with
  | nil => exact .nil _
  | step live fetched shaped observed grants _ ih =>
    exact .step live fetched shaped observed (permits_weaken subset grants) ih

theorem widen {sha : Bool} {base : Val} {scope : BorrowScope}
    {a b : Authority} {env : Crypto.X86_64.Environment scope} {tick : Nat}
    {s t : Cpu} {e : List Crypto.X86_64.Event} (subset : Subset a b)
    (actual : LinkedSchedule (family sha base) a env tick s e t) :
    LinkedSchedule (family sha base) b env tick s e t := by
  induction actual with
  | nil => exact .nil _ _
  | step live fetched shaped observed grants _ ih =>
    exact .step live fetched shaped observed (permits_weaken subset grants) ih

end Crypto.BlsFp2MulStandard.X86_64
