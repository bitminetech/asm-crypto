import Proofs.BlsFp2Inverse.ARMBody
import Proofs.BlsFp2Inverse.ARMScalarPublic

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (fieldValue)

private theorem Stage.keeps_canonical {base : Address} {c : Invocation base}
    {site : Site} {before after : State} (step : Stage c site before after)
    (slot : Slot) (notTarget : slot ≠ site.destination)
    (bound : valueAt (layout c.cpu) before.mem slot < modulus) :
    valueAt (layout c.cpu) after.mem slot < modulus :=
  (step.values.others slot notTarget).symm ▸ bound

private theorem norm_canonical {base : Address} {c : Invocation base} {before after : State}
    (stage : Stage c .norm before after) : fieldValue after.mem (layout c.cpu).output < modulus := by
  have bound := stage.canonical
  change valueAt (layout c.cpu) after.mem (.output 0) < modulus at bound
  rw [value_at_tracked (by decide : (Slot.output 0).tracked)] at bound
  simpa only [Slot.area, outputArea, Crypto.HMACSHA256.regionSlice, BitVec.add_zero] using bound

structure Location {base : Address} (c : Invocation base) (site : Site) (current : State) : Prop where
  pointers : Pointers c.cpu current
  context : CallContext c current
  pc : current.pc = base + BitVec.ofNat 64 (setupOffset site)
  live : current.status = .Running

private theorem Stage.next {base : Address} {c : Invocation base} {site next : Site} {s t : State}
    (stage : Stage c site s t) (later : site.armOffset + 4 = setupOffset next) :
    Location c next t :=
  ⟨stage.pointers, stage.context, by rw [stage.pc, later], stage.live⟩

structure TwoStages {base : Address} (c d : Invocation base) (site : Site) (s t : State) where
  left : State
  right : State
  trace : List InstructionObservation
  runLeft : LinkedExecution (imageAt base) s trace left
  runRight : LinkedExecution (imageAt base) t trace right
  resultLeft : Stage c site s left
  resultRight : Stage d site t right
  bound : trace.length ≤
    if site = .invertNorm then Crypto.BlsFpInverse.ARM64.Standard.instructionBound + 3 else 460

private theorem scalar_pair {base : Address} {c d : Invocation base} {s t : State}
    {site : Site} (ordinary : site.operation ≠ .inverse)
    (same : SamePublic c.cpu d.cpu) (a : Location c site s) (b : Location d site t)
    (one : ∃ out trace, LinkedExecution (imageAt base) s trace out ∧ Stage c site s out ∧
      ScalarTrace base site s out trace)
    (two : ∃ out trace, LinkedExecution (imageAt base) t trace out ∧ Stage d site t out ∧
      ScalarTrace base site t out trace) : Nonempty (TwoStages c d site s t) := by
  obtain ⟨u, trace, walk, stage, info⟩ := one
  obtain ⟨v, trace', walk', stage', info'⟩ := two
  have eq := scalar_public site ordinary same a.pointers b.pointers a.pc b.pc info info'
  have normal : site ≠ .invertNorm := fun h => ordinary (h.symm ▸ rfl)
  exact ⟨⟨u, v, trace, walk, eq.symm ▸ walk', stage, stage',
    by simpa only [if_neg normal] using scalar_trace_bound info⟩⟩

private theorem multiply_pair {base : Address} {c d : Invocation base} {s t : State}
    (site : Site) (op : site.operation = .multiply) (same : SamePublic c.cpu d.cpu)
    (left : Location c site s) (right : Location d site t)
    (low : valueAt (layout c.cpu) s.mem (leafSecond site) < modulus)
    (high : valueAt (layout d.cpu) t.mem (leafSecond site) < modulus) :
    Nonempty (TwoStages c d site s t) :=
  scalar_pair (by rw [op]; decide) same left right
    (multiply_stage c site op left.pointers left.context left.pc left.live low)
    (multiply_stage d site op right.pointers right.context right.pc right.live high)

private theorem add_pair {base : Address} {c d : Invocation base} {s t : State}
    (same : SamePublic c.cpu d.cpu) (ls : Location c .norm s) (rs : Location d .norm t)
    (x : valueAt (layout c.cpu) s.mem (.temporary 0) < modulus)
    (y : valueAt (layout c.cpu) s.mem (.temporary 48) < modulus)
    (x' : valueAt (layout d.cpu) t.mem (.temporary 0) < modulus)
    (y' : valueAt (layout d.cpu) t.mem (.temporary 48) < modulus) :
    Nonempty (TwoStages c d .norm s t) :=
  scalar_pair (by decide) same ls rs
    (add_stage c ls.pointers ls.context ls.pc ls.live x y)
    (add_stage d rs.pointers rs.context rs.pc rs.live x' y')

private theorem negate_pair {base : Address} {c d : Invocation base} {s t : State}
    (same : SamePublic c.cpu d.cpu) (ls : Location c .imag s) (rs : Location d .imag t)
    (a : valueAt (layout c.cpu) s.mem (.temporary 48) < modulus)
    (b : valueAt (layout d.cpu) t.mem (.temporary 48) < modulus) :
    Nonempty (TwoStages c d .imag s t) :=
  scalar_pair (by decide) same ls rs
    (negate_stage c ls.pointers ls.context ls.pc ls.live a)
    (negate_stage d rs.pointers rs.context rs.pc rs.live b)

private theorem invert_pair {base : Address} {c d : Invocation base} {s t : State}
    (same : SamePublic c.cpu d.cpu) (ls : Location c .invertNorm s) (rs : Location d .invertNorm t)
    (a : fieldValue s.mem (layout c.cpu).output < modulus)
    (b : fieldValue t.mem (layout d.cpu).output < modulus) :
    Nonempty (TwoStages c d .invertNorm s t) := by
  obtain ⟨u, v, trace, steps, one, two, left, right⟩ :=
    inverse_stage_pair c d same ls.pointers rs.pointers ls.context rs.context ls.pc rs.pc ls.live rs.live a b
  exact ⟨⟨u, v, trace, one, two, left, right, by simpa only [if_pos rfl] using steps⟩⟩

structure BodyResult {base : Address} (c : Invocation base) (first last : State) : Prop where
  pointers : Pointers c.cpu last
  context : CallContext c last
  pc : last.pc = base + 128#64
  live : last.status = .Running
  kept : Kept first last
  memory : MemoryRun (layout c.cpu) (nestedFrame c.cpu) first.mem sites last.mem

def bodyBound : Nat := Crypto.BlsFpInverse.ARM64.Standard.instructionBound + 2763

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem body_pair {base : Address} {c d : Invocation base} {s t : State} (same : SamePublic c.cpu d.cpu)
    (ls : Location c .squareReal s) (rs : Location d .squareReal t)
    (x : valueAt (layout c.cpu) s.mem (.input 0) < modulus)
    (y : valueAt (layout c.cpu) s.mem (.input 48) < modulus)
    (x' : valueAt (layout d.cpu) t.mem (.input 0) < modulus)
    (y' : valueAt (layout d.cpu) t.mem (.input 48) < modulus) :
    ∃ u v trace, trace.length ≤ bodyBound ∧
      LinkedExecution (imageAt base) s trace u ∧ LinkedExecution (imageAt base) t trace v ∧
      BodyResult c s u ∧ BodyResult d t v := by
  obtain ⟨a⟩ := multiply_pair .squareReal rfl same ls rs x x'
  obtain ⟨b⟩ := multiply_pair .squareImag rfl same (a.resultLeft.next rfl) (a.resultRight.next rfl)
    (a.resultLeft.keeps_canonical (.input 48) (by decide) y)
    (a.resultRight.keeps_canonical (.input 48) (by decide) y')
  obtain ⟨m⟩ := add_pair same (b.resultLeft.next rfl) (b.resultRight.next rfl)
    (b.resultLeft.keeps_canonical (.temporary 0) (by decide) a.resultLeft.canonical) b.resultLeft.canonical
    (b.resultRight.keeps_canonical (.temporary 0) (by decide) a.resultRight.canonical) b.resultRight.canonical
  obtain ⟨i⟩ := invert_pair same (m.resultLeft.next rfl) (m.resultRight.next rfl)
    (norm_canonical m.resultLeft) (norm_canonical m.resultRight)
  obtain ⟨r⟩ := multiply_pair .real rfl same (i.resultLeft.next rfl) (i.resultRight.next rfl)
    i.resultLeft.canonical i.resultRight.canonical
  obtain ⟨w⟩ := multiply_pair .imagMagnitude rfl same (r.resultLeft.next rfl) (r.resultRight.next rfl)
    (r.resultLeft.keeps_canonical (.temporary 0) (by decide) i.resultLeft.canonical)
    (r.resultRight.keeps_canonical (.temporary 0) (by decide) i.resultRight.canonical)
  obtain ⟨n⟩ := negate_pair same (w.resultLeft.next rfl) (w.resultRight.next rfl)
    w.resultLeft.canonical w.resultRight.canonical
  have runLeft := a.runLeft.append (b.runLeft.append (m.runLeft.append
    (i.runLeft.append (r.runLeft.append (w.runLeft.append n.runLeft)))))
  have runRight := a.runRight.append (b.runRight.append (m.runRight.append
    (i.runRight.append (r.runRight.append (w.runRight.append n.runRight)))))
  have boundA := a.bound
  have boundB := b.bound
  have boundM := m.bound
  have boundI := i.bound
  have boundR := r.bound
  have boundW := w.bound
  have boundN := n.bound
  refine ⟨n.left, n.right, _, ?_, runLeft, runRight,
    ⟨n.resultLeft.pointers, n.resultLeft.context, n.resultLeft.pc, n.resultLeft.live, ?_, ?_⟩,
    ⟨n.resultRight.pointers, n.resultRight.context, n.resultRight.pc, n.resultRight.live, ?_, ?_⟩⟩
  · simp only [List.length_append, bodyBound]
    simp (config := {decide := true}) only [if_pos, if_neg] at boundA boundB boundM boundI boundR boundW boundN
    omega
  · exact a.resultLeft.kept.trans (b.resultLeft.kept.trans (m.resultLeft.kept.trans
      (i.resultLeft.kept.trans (r.resultLeft.kept.trans (w.resultLeft.kept.trans n.resultLeft.kept)))))
  · exact .cons a.resultLeft.transaction (.cons b.resultLeft.transaction (.cons m.resultLeft.transaction
      (.cons i.resultLeft.transaction (.cons r.resultLeft.transaction (.cons w.resultLeft.transaction
        (.cons n.resultLeft.transaction (.done _)))))))
  · exact a.resultRight.kept.trans (b.resultRight.kept.trans (m.resultRight.kept.trans
      (i.resultRight.kept.trans (r.resultRight.kept.trans (w.resultRight.kept.trans n.resultRight.kept)))))
  · exact .cons a.resultRight.transaction (.cons b.resultRight.transaction (.cons m.resultRight.transaction
      (.cons i.resultRight.transaction (.cons r.resultRight.transaction (.cons w.resultRight.transaction
        (.cons n.resultRight.transaction (.done _)))))))

end Crypto.BlsFp2Inverse.ARM64
