import Proofs.BlsFp6SubStandard.ARMCode

namespace Crypto.BlsFp6SubStandard.ARM64

open Arm64
open Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64
  (Replay checkStraightLine checkStraightLine_permitted fragment_replay call_state decodeAt)

abbrev ChildSegment := Crypto.BlsFp2SubStandard.ARM64.Segment

inductive Segment
  | wrapper
  | child (segment : ChildSegment)

def program (base : Word) : Segment → Arm64.Program
  | .wrapper => wrapper base
  | .child segment => Crypto.BlsFp2SubStandard.ARM64.program (childBase base) segment

abbrev Path (base : Word) := LinkedExecution (program base)

theorem child_path {base : Word} {s t : State} {events : List InstructionObservation}
    (run : Crypto.BlsFp2SubStandard.ARM64.Path (childBase base) s events t) :
    Path base s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op segment events allowed running site fetched rest ih =>
    exact .step (routine := Segment.child segment) allowed running site fetched ih

theorem wrapper_path {base : Word} {s : State} {off : Nat} {ops : List Instr}
    (checked : checkStraightLine wrapper off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (wrapper base).CodeLoaded s.mem)
    (running : (runDecoded ops s).status = .Running) :
    ∃ events, Replay (wrapper base) s ops events (runDecoded ops s) ∧
      Path base s events (runDecoded ops s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc loaded running
  exact ⟨events, replay, replay_linked (routine := Segment.wrapper) replay (checkStraightLine_permitted checked)⟩

def invoke (base : Word) (off : Nat) (s : State) : State :=
  (s.writeReg64 .lr (base + BitVec.ofNat 64 (off + 4))).setPC (childBase base)

theorem branch_effect {base : Word} {s : State} {off : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 off) (site : off = 28 ∨ off = 44 ∨ off = 60) :
    execute (branch off) s = invoke base off s := by
  rcases site with rfl | rfl | rfl <;>
    rw [branch, call_state, pc] <;>
    simp [invoke, childBase, Image.arm64ChildDelta, BitVec.add_assoc]

theorem branch_path {base : Word} {s : State} {off : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 off) (entry : off = 28 ∨ off = 44 ∨ off = 60)
    (loaded : (wrapper base).CodeLoaded s.mem) (running : s.status = .Running) :
    Path base s [instructionObservation (branch off) s] (invoke base off s) := by
  have bound : off < 2^64 := by rcases entry with rfl | rfl | rfl <;> decide
  have declared : decodeAt wrapper off = some (branch off) := by
    rcases entry with rfl | rfl | rfl
    · exact checked_fragments.2.1
    · exact checked_fragments.2.2.2.1
    · exact checked_fragments.2.2.2.2.2.1
  have site : (wrapper base).fetch s.pc = some (branch off) := by
    have delta : (s.pc - base).toNat = off := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    change (((wrapper base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [delta]
    exact declared
  rw [← branch_effect pc entry]
  exact .step (routine := Segment.wrapper) (.call _) running site (loaded_fetch_of_fetch loaded site)
    (.nil _ (by rw [branch, call_state]; exact running))

end Crypto.BlsFp6SubStandard.ARM64
