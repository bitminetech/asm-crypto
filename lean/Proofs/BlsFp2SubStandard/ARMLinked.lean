import Proofs.BlsFp2SubStandard.ARMFrame
import Proofs.ARM64.LinkedExecution

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace Crypto.BlsFp2SubStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay call_state)
open Crypto.ChaCha20.ARM64 (execute)

inductive Segment
  | wrapper | scalar

def program (base : Word) : Segment → Arm64.Program
  | .wrapper => wrapper base
  | .scalar => scalar base

abbrev Path (base : Word) := LinkedExecution (program base)

theorem wrapper_path {base : Word} {s : Arm64.State} {off : Nat} {ops : List Arm64.Instr}
    (checked : checkStraightLine wrapper off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (wrapper base).CodeLoaded s.mem)
    (running : (runDecoded ops s).status = .Running) :
    ∃ events, Replay (wrapper base) s ops events (runDecoded ops s) ∧
      Path base s events (runDecoded ops s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc loaded running
  exact ⟨events, replay, replay_linked (routine := Segment.wrapper) replay (checkStraightLine_permitted checked)⟩

theorem branch_path {base : Word} {s : Arm64.State} {off : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 off) (bound : off < 2^64)
    (declared : Crypto.Poly1305.ARM64.decodeAt wrapper off = some (branch off))
    (loaded : (wrapper base).CodeLoaded s.mem) (running : s.status = .Running) :
    Path base s [instructionObservation (branch off) s] (execute (branch off) s) := by
  have site : (wrapper base).fetch s.pc = some (branch off) := by
    have atSite : (s.pc - base).toNat = off := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    change (((wrapper base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact declared
  have fetched := loaded_fetch_of_fetch loaded site
  have next : (execute (branch off) s).status = .Running := by rw [branch, call_state]; exact running
  exact .step (routine := Segment.wrapper) (.call _) running site fetched (.nil _ next)

theorem branch_effect {base : Word} {s : Arm64.State} {off : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 off) (site : off = 28 ∨ off = 44) :
    execute (branch off) s =
      (s.writeReg64 .lr (base + BitVec.ofNat 64 (off + 4))).setPC (scalarBase base) := by
  rcases site with rfl | rfl <;>
    rw [branch, call_state, pc] <;>
    simp [scalarBase, Image.arm64ScalarDelta, BitVec.add_assoc]

theorem scalar_path {base : Word} (call : Crypto.BlsFpSub.ARM64.Standard.Caller (scalarBase base)) :
    ∃ events, Replay (scalar base) call.cpu Crypto.BlsFpSub.ARM64.Standard.fullCode events
      (runDecoded Crypto.BlsFpSub.ARM64.Standard.fullCode call.cpu) ∧
      Path base call.cpu events (runDecoded Crypto.BlsFpSub.ARM64.Standard.fullCode call.cpu) := by
  obtain ⟨events, replay⟩ := Crypto.BlsFpSub.ARM64.Standard.native_path call
  have allowed : Crypto.BlsFpSub.ARM64.Standard.fullCode.all Crypto.Poly1305.ARM64.localInstruction = true := by
    decide +kernel
  exact ⟨events, replay, replay_linked (routine := Segment.scalar) replay allowed⟩

end Crypto.BlsFp2SubStandard.ARM64
