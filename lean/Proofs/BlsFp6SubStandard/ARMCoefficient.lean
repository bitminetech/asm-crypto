import Proofs.BlsFp6SubStandard.ARMInvocation
import Proofs.BlsFp6SubStandard.ARMEntry

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsFp6SubStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

def value (c : State) (i : Fin 3) (hi : Bool) : Words :=
  let region := Crypto.BlsFp2SubStandard.ARM64.lane
  Crypto.BlsFpSub.subtractResidues (readWords c.mem (region (lane (left c) i) hi).base)
    (readWords c.mem (region (lane (right c) i) hi).base)

structure ChildEffect {base : Word} (c : Call base) (i : Fin 3) (s t : State) : Prop where
  live : t.status = .Running
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  status : t.readReg64 .x0 = 0#64
  keeps : RegisterFrame nativeSaved s t
  words : ∀ hi, readWords t.mem (Crypto.BlsFp2SubStandard.ARM64.lane (lane (dst c.cpu) i) hi).base = value c.cpu i hi
  unchanged : ∀ p, ¬ (lowerFrame c.cpu).Contains p → ¬ (lane (dst c.cpu) i).Contains p →
    t.mem.cells p = s.mem.cells p
  read : ∀ p, s.mem.canRead p 1 = true → t.mem.canRead p 1 = true

theorem child_stage {base : Word} {c : Call base} {i s} (r : Ready c i s)
    (stackRead : ∀ p, (lowerFrame c.cpu).Contains p → s.mem.canRead p 1 = true) :
    let child := childCall r stackRead
    ∃ route : Crypto.BlsFp2SubStandard.ARM64.Routes child, ∃ t,
      Path base s route.observations t ∧ ChildEffect c i s t := by
  let child := childCall r stackRead
  obtain ⟨route, replay⟩ := Crypto.BlsFp2SubStandard.ARM64.run child
  let t := Crypto.BlsFp2SubStandard.ARM64.finish (childBase base) s
  have running := Crypto.BlsFp2SubStandard.ARM64.result_state child route.lowReady route.highReady
  have saved := Crypto.BlsFp2SubStandard.ARM64.preserved child route.lowReady route.highReady
  have outEq : Crypto.BlsFp2SubStandard.ARM64.dst s = lane (dst c.cpu) i := by
    unfold Crypto.BlsFp2SubStandard.ARM64.dst
    rw [r.dst]
    rfl
  have la : Crypto.BlsFp2SubStandard.ARM64.left s = lane (left c.cpu) i := by
    unfold Crypto.BlsFp2SubStandard.ARM64.left
    rw [r.left]
    rfl
  have rb : Crypto.BlsFp2SubStandard.ARM64.right s = lane (right c.cpu) i := by
    unfold Crypto.BlsFp2SubStandard.ARM64.right
    rw [r.right]
    rfl
  refine ⟨route, t, child_path replay, running.1, running.2.1, running.2.2.1, running.2.2.2,
    saved, ?_, ?_, ?_⟩
  · intro hi
    have words := Crypto.BlsFp2SubStandard.ARM64.output_word child route.lowReady route.highReady hi
    change readWords t.mem (Crypto.BlsFp2SubStandard.ARM64.lane (Crypto.BlsFp2SubStandard.ARM64.dst s) hi).base =
      Crypto.BlsFp2SubStandard.ARM64.answer s hi at words
    unfold Crypto.BlsFp2SubStandard.ARM64.answer at words
    rw [outEq, la, rb, inputs_lower r hi, inputs_right r hi] at words
    exact words
  · intro p offStack offLane
    have preserves := Crypto.BlsFp2SubStandard.ARM64.outside_result child
      route.lowReady route.highReady p
    exact preserves (outEq.symm ▸ offLane) ((child_stack r).symm ▸ offStack)
  · intro p hp
    have memory := Crypto.BlsFp2SubStandard.ARM64.serial_memory child route.lowReady route.highReady
    change t.mem = _ at memory
    rw [memory]
    unfold Crypto.BlsFp2SubStandard.ARM64.answerMemory Crypto.BlsFp2SubStandard.ARM64.savedMemory writeWords
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
      (writeWords_canRead _ _ _ _ _ _ hp))

end Crypto.BlsFp6SubStandard.ARM64
