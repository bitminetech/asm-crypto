import Proofs.BlsFp2MulNrStandard.ARMFrame
import Proofs.ARM64.LinkedExecution

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay call_state)
open Crypto.ChaCha20.ARM64 (execute)

inductive Segment
  | wrapper | sub | add

def program (base : Word) : Segment → Arm64.Program
  | .wrapper => wrapper base
  | .sub => scalar base false
  | .add => scalar base true

abbrev Path (base : Word) := LinkedExecution (program base)

theorem wrapper_path {base : Word} {s : Arm64.State} {off : Nat} {ops : List Arm64.Instr}
    (checked : checkStraightLine wrapper off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (wrapper base).CodeLoaded s.mem)
    (running : (runDecoded ops s).status = .Running) :
    ∃ events, Replay (wrapper base) s ops events (runDecoded ops s) ∧
      Path base s events (runDecoded ops s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc loaded running
  exact ⟨events, replay, replay_linked (routine := Segment.wrapper) replay (checkStraightLine_permitted checked)⟩

theorem branch_path {base : Word} {s : Arm64.State} {off : Nat} {hi : Bool}
    (pc : s.pc = base + BitVec.ofNat 64 off) (bound : off < 2^64)
    (declared : Crypto.Poly1305.ARM64.decodeAt wrapper off = some (branch hi off))
    (loaded : (wrapper base).CodeLoaded s.mem) (running : s.status = .Running) :
    Path base s [instructionObservation (branch hi off) s] (execute (branch hi off) s) := by
  have site : (wrapper base).fetch s.pc = some (branch hi off) := by
    have atSite : (s.pc - base).toNat = off := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    change (((wrapper base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact declared
  have fetched := loaded_fetch_of_fetch loaded site
  have next : (execute (branch hi off) s).status = .Running := by rw [branch, call_state]; exact running
  exact .step (routine := Segment.wrapper) (.call _) running site fetched (.nil _ next)

theorem branch_effect {base : Word} {s : Arm64.State} (hi : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (if hi then 52 else 36)) :
    execute (branch hi (if hi then 52 else 36)) s =
      (s.writeReg64 .lr (base + BitVec.ofNat 64 ((if hi then 52 else 36) + 4))).setPC (scalarBase base hi) := by
  cases hi <;> rw [branch, call_state, pc] <;>
    simp [scalarBase, scalarDelta, Image.arm64SubDelta, Image.arm64AddDelta, BitVec.add_assoc]

theorem sub_path {base : Word} (call : Crypto.BlsFpSub.ARM64.Standard.Caller (scalarBase base false)) :
    ∃ events, Replay (scalar base false) call.cpu Crypto.BlsFpSub.ARM64.Standard.fullCode events
      (runDecoded Crypto.BlsFpSub.ARM64.Standard.fullCode call.cpu) ∧
      Path base call.cpu events (runDecoded Crypto.BlsFpSub.ARM64.Standard.fullCode call.cpu) := by
  obtain ⟨events, replay⟩ := Crypto.BlsFpSub.ARM64.Standard.native_path call
  have allowed : Crypto.BlsFpSub.ARM64.Standard.fullCode.all Crypto.Poly1305.ARM64.localInstruction = true := by
    decide +kernel
  exact ⟨events, replay, replay_linked (routine := Segment.sub) replay allowed⟩

theorem add_path {base : Word} (call : Crypto.BlsFpAdd.ARM64.Standard.Call (scalarBase base true)) :
    ∃ events, Replay (scalar base true) call.cpu Crypto.BlsFpAdd.ARM64.Standard.fullCode events
      (runDecoded Crypto.BlsFpAdd.ARM64.Standard.fullCode call.cpu) ∧
      Path base call.cpu events (runDecoded Crypto.BlsFpAdd.ARM64.Standard.fullCode call.cpu) := by
  obtain ⟨events, replay⟩ := Crypto.BlsFpAdd.ARM64.Standard.native_path call
  have allowed : Crypto.BlsFpAdd.ARM64.Standard.fullCode.all Crypto.Poly1305.ARM64.localInstruction = true := by
    decide +kernel
  exact ⟨events, replay, replay_linked (routine := Segment.add) replay allowed⟩

end Crypto.BlsFp2MulNrStandard.ARM64
