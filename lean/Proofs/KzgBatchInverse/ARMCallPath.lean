import Proofs.KzgBatchInverse.ARMLaunch

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def callEvents (k : Site) (s : State) :=
  decodedEvents (arguments k) s ++ [instructionObservation (callAt (site k) (delta k)) (prepared k s)]

private theorem args_ok (k : Site) : checkStraightLine wrapper (startPC k) (arguments k) = true := by
  cases k with
  | forward => exact fragments.forwardArgsOK
  | invert => exact fragments.inverseArgsOK
  | output => exact fragments.outputArgsOK
  | suffix => exact fragments.suffixArgsOK

private theorem jump_ok (k : Site) : Crypto.Poly1305.ARM64.decodeAt wrapper (site k) =
    some (callAt (site k) (delta k)) := by
  cases k with
  | forward => exact fragments.forwardCallOK
  | invert => exact fragments.inverseCallOK
  | output => exact fragments.outputCallOK
  | suffix => exact fragments.suffixCallOK

variable {c d : Context} {s t : State} {k : Site} {i : Nat}

theorem Cursor.invoke (h : Cursor c i (startPC k) s) :
    c.Path s (callEvents k s) (entered k s) := by
  have pc : (prepared k s).pc = c.base + BitVec.ofNat 64 (site k) := by
    change s.pc + BitVec.ofNat 64 (argSize k) = _
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add,position]
  have live : (prepared k s).status = .Running := by cases k <;> exact h.live
  have path : c.Path s (decodedEvents (arguments k) s) (prepared k s) := by
    rw [← prepare_effect]
    exact segment (args_ok k) h.pc h.ready.code (by rw [prepare_effect];exact live)
  exact path.append (jump (jump_ok k) (.call _) pc (by cases k <;> decide)
    (path.keeps_code h.ready.code) live ((entered_effect _ _ s h.pc).live.trans h.live))

theorem Cursor.launch (h : Cursor c i (startPC k) s) :
    Launch c k i s (entered k s) :=
  ⟨h,entered_effect c.base k s h.pc,⟨_,h.invoke⟩⟩

end Crypto.Kzg.BatchInverse.ARM64
