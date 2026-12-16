import Proofs.KzgFft.ARMCalls

namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def prepared (k : Field) (s : State) := runDecoded (arguments k) s

def callEvents (k : Field) (s : State) :=
  decodedEvents (arguments k) s ++ [instructionObservation (callAt (site k) (delta k)) (prepared k s)]

private theorem args_ok (k : Field) : linearCheck (startPC k) (arguments k) = true := by
  cases k with
  | mul => exact fragments.productArgsOK
  | sub => exact fragments.diffArgsOK
  | add => exact fragments.sumArgsOK
  | double => exact fragments.doubleArgsOK
  | scale => exact fragments.scaleArgsOK

private theorem jump_ok (k : Field) : Crypto.Poly1305.ARM64.decodeAt wrapper (site k) =
    some (callAt (site k) (delta k)) := by
  cases k with
  | mul => exact fragments.productCallOK
  | sub => exact fragments.diffCallOK
  | add => exact fragments.sumCallOK
  | double => exact fragments.doubleCallOK
  | scale => exact fragments.scaleCallOK

variable {c d : Context} {s t : State} {k : Field} {i : Nat}


theorem prepared_live (k : Field) (s : State) : (prepared k s).status = s.status := by
  exact (prepare_effect k s).2.2.2.1

theorem call_path (h : Ready c s) (start : s.pc = c.base + BitVec.ofNat 64 (startPC k))
    (alive : s.status = .Running) :
    c.Path s (callEvents k s) (entered k (prepared k s)) := by
  have pc : (prepared k s).pc = c.base + BitVec.ofNat 64 (site k) :=
    (prepare_effect k s).positioned start
  have live := (prepared_live k s).trans alive
  have path : c.Path s (decodedEvents (arguments k) s) (prepared k s) :=
    segment (r := .main) rfl (args_ok k) start h.code live
  exact path.append (jump (jump_ok k) (.call _) pc (by cases k <;> decide)
    (path.keeps_code h.code) live ((call_transfer c.base k _ pc).2.2.2.2.1.trans live))

end Crypto.Kzg.Fft.ARM64
