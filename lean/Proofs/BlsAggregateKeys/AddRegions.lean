import Proofs.BlsAggregateKeys.Preservation

namespace Crypto.BlsAggregateKeys

open Crypto.Baseline (Address Region)
open Crypto.BlsG1AddAffine (Layout inputRegion)
open Crypto.BlsG1Double (pointRegion)

/-- The affine input uses only the leading 96 bytes of the validated point.
    The result may therefore start at offset 240 even though validation writes
    all 144 bytes of the temporary point. -/
structure AddRegions (f : Stack) (slot : Nat) (scratch : Region) (l : Layout) : Prop where
  good : f.Good
  afterInputs : 240 ≤ slot
  room : slot + 144 + f.saved ≤ f.caller
  stack : scratch.Valid
  subset : ∀ p, scratch.Contains p → f.callee.Contains p
  first : l.first = f.low
  second : l.second = f.low + 144#64
  destination : l.destination = f.low + BitVec.ofNat 64 slot

namespace AddRegions
variable {f : Stack} {slot : Nat} {scratch : Region} {l : Layout} (a : AddRegions f slot scratch l)
include a

theorem inputs (side : Bool) :
    inputRegion l side = if side then f.affine else f.accumulator := by
  cases side
  · rw [Stack.accumulator_eq,← a.first];rfl
  · rw [Stack.affine_eq,← a.second];rfl

theorem output : pointRegion l.destination = f.result slot := by
  rw [Stack.result_eq,a.destination];rfl

theorem source_valid (side : Bool) : (inputRegion l side).Valid := by
  rw [a.inputs]
  have := a.good.fits
  cases side
  · exact a.good.extent _ _ (by unfold Stack.bytes;omega)
  · exact a.good.extent _ _ (by unfold Stack.bytes;omega)

theorem dest_valid : (pointRegion l.destination).Valid := by
  rw [a.output]
  have := a.room
  exact a.good.extent _ _ (by unfold Stack.bytes;omega)

theorem apart (side : Bool) : (pointRegion l.destination).Disjoint (inputRegion l side) := by
  rw [a.output,a.inputs]
  obtain ⟨x,y,_⟩ := a.good.result_separate slot a.afterInputs a.room
  cases side
  · exact fun p h => x p ⟨h.2,h.1⟩
  · exact fun p h => y p ⟨h.2,h.1⟩

theorem source_inside (side : Bool) (p : Address) (hit : (inputRegion l side).Contains p) :
    f.workspace.Contains p := by
  rw [a.inputs] at hit
  have := a.good.fits
  cases side
  · exact a.good.subset f.child 144 _ _ (by omega) (by omega) a.good.workspace_fits p hit
  · exact a.good.subset (f.child+144) 96 _ _ (by omega) (by omega) a.good.workspace_fits p hit

theorem dest_inside (p : Address) (hit : (pointRegion l.destination).Contains p) :
    f.workspace.Contains p := by
  rw [a.output] at hit
  exact (a.good.result_separate slot a.afterInputs a.room).2.2 _ hit

theorem stack_source (side : Bool) : scratch.Disjoint (inputRegion l side) :=
  fun p h => a.good.callee_workspace p ⟨a.subset _ h.1,a.source_inside _ _ h.2⟩

theorem stack_output : scratch.Disjoint (pointRegion l.destination) :=
  fun p h => a.good.callee_workspace p ⟨a.subset _ h.1,a.dest_inside _ h.2⟩

theorem stack_area (p : Address) (hit : scratch.Contains p) : f.area.Contains p :=
  a.good.inside 0 f.child (by unfold Stack.bytes;omega) p (a.subset _ hit)

theorem output_area (p : Address) (hit : (pointRegion l.destination).Contains p) : f.area.Contains p :=
  a.good.inside _ _ a.good.workspace_fits p (a.dest_inside _ hit)

theorem input_area (side : Bool) (p : Address) (hit : (inputRegion l side).Contains p) :
    f.area.Contains p :=
  a.good.inside _ _ a.good.workspace_fits p (a.source_inside side _ hit)

theorem preserved {m t : Arm64.Memory}
    (frame : ∀ x, ¬((pointRegion l.destination).Contains x ∨ scratch.Contains x) → t.cells x = m.cells x) :
    Preserves f m t := by
  apply Preserves.add a.good slot a.afterInputs a.room
  rw [← a.output]
  exact fun x c d => frame x (fun hit => hit.elim d (fun h => c (a.subset x h)))

end AddRegions
end Crypto.BlsAggregateKeys
