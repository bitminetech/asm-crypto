import Proofs.Ed25519PointEncode.ARM64FieldReplay

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (fieldRegion)
open Crypto.Poly1305.ARM64 (ScheduledExecution)

structure IncludedScope (child parent : BorrowScope) : Prop where
  protectedInside : ∀ p, child.protected p → parent.protected p
  exclusiveInside : ∀ p, child.exclusive p → parent.exclusive p

def IncludedScope.environment {child parent : BorrowScope} (included : IncludedScope child parent)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) :
    BorrowEnvironment child (fun _ => True) where
  advance t := env.advance (tick + t)
  event t := env.event (tick + t)
  cpu t := env.cpu (tick + t)
  cells t s _ p h := env.cells (tick + t) s trivial p (included.protectedInside p h)
  accesses t s _ := by
    have h := env.accesses (tick + t) s trivial
    exact ⟨fun p he => h.1 p (included.exclusiveInside p he),
      fun p hp => h.2.1 p (included.protectedInside p hp),
      fun p hp => h.2.2.1 p (included.protectedInside p hp),
      fun p hp => h.2.2.2 p (included.protectedInside p hp)⟩

theorem IncludedScope.access {child parent : BorrowScope} (included : IncludedScope child parent)
    {e : AccessEvent} (rights : CallAccess child e) : CallAccess parent e :=
  ⟨fun p h => included.protectedInside p (rights.1 p h),
    fun p h => included.exclusiveInside p (rights.2.1 p h), rights.2.2⟩

theorem multiplyScope {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (tail : FieldTail c s (multiplyStage x)) :
    IncludedScope (Crypto.Ed25519.FeMul.ARM64.mulScope (multiplyRegion base).base (childMultiply x tail).cpu)
      (borrow base c.cpu) := by
  let child := (multiplyStage x).enter s
  have leftFits : coordinateOffset x + 32 ≤ 128 := by cases x <;> decide
  have resultFits : freezeSourceOffset x + 32 ≤ 448 := by cases x <;> decide
  have exclusive (p : Word) :
      (fieldRegion (Crypto.Ed25519.FeMul.ARM64.resultAddr child)).Contains p ∨
      (Crypto.Ed25519.FeMul.ARM64.scratchRegion child).Contains p → (stackRegion c.cpu).Contains p := by
    rw [mulResult x tail, mulScratch x tail]
    exact fun h => h.elim (slice_inside c.stackValid resultFits (by decide) p)
      (slice_inside c.stackValid (by decide : 192 + 64 ≤ 448) (by decide) p)
  refine ⟨?_, fun p h => .inl (exclusive p h)⟩
  intro p h
  rcases h with ((code | ⟨left | right, _⟩) | written)
  · exact .inl (.inr (.inr (.inl code)))
  · change (fieldRegion (Crypto.Ed25519.FeMul.ARM64.leftAddr child)).Contains p at left
    rw [mulLeft x tail] at left
    exact .inl (.inr (.inr (.inr (.inr (.inr (slice_inside c.inputFits leftFits (by decide) p left))))))
  · change (fieldRegion (Crypto.Ed25519.FeMul.ARM64.rightAddr child)).Contains p at right
    rw [mulRight x tail] at right
    exact .inr (.inl (slice_inside c.stackValid (by decide : 256 + 32 ≤ 448) (by decide) p right))
  · exact .inr (.inl (exclusive p written))

theorem freezeScope {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (tail : FieldTail c s (freezeStage x)) :
    IncludedScope (Crypto.Ed25519.Freeze.ARM64.Standard.freezeScope (freezeRegion base).base (childFreeze x tail).cpu)
      (borrow base c.cpu) := by
  let child := (freezeStage x).enter s
  have exclusive (p : Word) (h : (fieldRegion (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr child)).Contains p) :
      (stackRegion c.cpu).Contains p := by
    rw [freezeCallDestination x tail] at h
    exact slice_inside c.stackValid (freezeDestinationFits x) (by decide) p h
  refine ⟨?_, fun p h => .inl (exclusive p h)⟩
  intro p h
  rcases h with ((code | ⟨left | right, _⟩) | written)
  · exact .inl (.inr (.inr (.inr (.inl code))))
  · change (fieldRegion (Crypto.Ed25519.Freeze.ARM64.Standard.inputAddr child)).Contains p at left
    rw [freezeCallSource x tail] at left
    exact .inr (.inl (slice_inside c.stackValid (freezeSourceFits x) (by decide) p left))
  · change (fieldRegion (Crypto.Ed25519.Freeze.ARM64.Standard.inputAddr child)).Contains p at right
    rw [freezeCallSource x tail] at right
    exact .inr (.inl (slice_inside c.stackValid (freezeSourceFits x) (by decide) p right))
  · exact .inr (.inl (exclusive p written))

theorem runEncoderMultiply {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (tail : FieldTail c s (multiplyStage x)) (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True))
    (tick : Nat) :
    ∃ out seen, ScheduledExecution (Crypto.Ed25519.FeMul.ARM64.image (multiplyRegion base).base)
      ((multiplyScope x tail).environment env tick) 0 (multiplyStage x |>.enter s) seen out ∧
      seen.length ≤ 152 ∧ Crypto.Ed25519.FeMul.ARM64.Standard.Result (childMultiply x tail) out ∧
      ∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, seen, _, path, bound, value, owned⟩ :=
    runMultiply (childMultiply x tail) ((multiplyScope x tail).environment env tick)
  exact ⟨out, seen, path, bound, value, fun e h => (multiplyScope x tail).access (owned e h)⟩

theorem runEncoderFreeze {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (tail : FieldTail c s (freezeStage x)) (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True))
    (tick : Nat) :
    ∃ out seen, ScheduledExecution (Crypto.Ed25519.Freeze.ARM64.image (freezeRegion base).base)
      ((freezeScope x tail).environment env tick) 0 (freezeStage x |>.enter s) seen out ∧
      seen.length ≤ 31 ∧ Crypto.Ed25519.Freeze.ARM64.Standard.Result (childFreeze x tail) out ∧
      ∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, seen, _, path, bound, value, _, owned⟩ :=
    runFreeze (childFreeze x tail) ((freezeScope x tail).environment env tick)
  exact ⟨out, seen, path, bound, value, fun e h => (freezeScope x tail).access (owned e h)⟩

end Crypto.Ed25519.PointEncode.ARM64
