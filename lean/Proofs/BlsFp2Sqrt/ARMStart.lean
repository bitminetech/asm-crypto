import Proofs.BlsFp2Sqrt.ARMDispatch

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)

theorem prologue_check : checkStraightLine wrapperImage 0 enter = true := by decide +kernel

theorem start {base : Address} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (captured c.cpu) ∧
      Captured base c.cpu ∧ Context base c.cpu (captured c.cpu) := by
  have facts := capture_effect c
  have running : (captured c.cpu).status = .Running := facts.live.trans c.active
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, replay⟩ := fragment_replay prologue_check pc (c.loaded .wrapper) running
  have path : LinkedExecution (imageAt base) c.cpu events (captured c.cpu) :=
    replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted prologue_check)
  exact ⟨events, path, facts, ⟨fun i => path.keeps_code (c.loaded i),
    fun p permission => keeps_read path p 1 permission,
    fun p permission => keeps_write path p 1 permission,
    fun p constant => captured_outside c facts p (fun hit =>
      c.constantsDisjoint p (.inr (saved_inside c p hit)) constant),
    fun p input => captured_outside c facts p (fun hit => c.stackInput p ⟨saved_inside c p hit, input⟩),
    fun _ _ => rfl,
    fun p outside => captured_outside c facts p (fun hit => outside (saved_inside c p hit))⟩⟩

end Crypto.BlsFp2Sqrt.ARM64
