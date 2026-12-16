import Proofs.KzgEvaluate.ARMFieldPair

namespace Crypto.Kzg.Evaluate.ARM64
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

def prepared (k : Site) (s : State) := runDecoded (arguments k) s

def callEvents (k : Site) (s : State) :=
  decodedEvents (arguments k) s ++ [instructionObservation (callAt (site k) (delta k)) (prepared k s)]

private theorem args_ok (k : Site) : checkStraightLine wrapper (startPC k) (arguments k) = true := by
  cases k with
  | sub => exact fragments.subArgsOK
  | batch => exact fragments.batchArgsOK
  | scale => exact fragments.scaleArgsOK
  | weight => exact fragments.weightArgsOK
  | add => exact fragments.addArgsOK
  | power => exact fragments.powerArgsOK
  | minus => exact fragments.minusArgsOK
  | factor => exact fragments.factorArgsOK
  | finish => exact fragments.finishArgsOK

private theorem jump_ok (k : Site) : Crypto.Poly1305.ARM64.decodeAt wrapper (site k) =
    some (callAt (site k) (delta k)) := by
  cases k with
  | sub => exact fragments.subCallOK
  | batch => exact fragments.batchCallOK
  | scale => exact fragments.scaleCallOK
  | weight => exact fragments.weightCallOK
  | add => exact fragments.addCallOK
  | power => exact fragments.powerCallOK
  | minus => exact fragments.minusCallOK
  | factor => exact fragments.factorCallOK
  | finish => exact fragments.finishCallOK

variable {c d : Context} {s t : State} {k : Site} {i : Nat}


theorem prepared_live (k : Site) (s : State) : (prepared k s).status = s.status := by
  cases k <;> simp only [prepared,arguments,subArgs_bytes,batchArgs_bytes,scaleArgs_bytes,weightArgs_bytes,addArgs_bytes,powerArgs_bytes,minusArgs_bytes,factorArgs_bytes,finishArgs_bytes] <;> rfl

theorem call_path (h : Ready c s) (start : s.pc = c.base + BitVec.ofNat 64 (startPC k))
    (alive : s.status = .Running) :
    c.Path s (callEvents k s) (entered k (prepared k s)) := by
  have pc : (prepared k s).pc = c.base + BitVec.ofNat 64 (site k) :=
    (prepare_effect k s).positioned start
  have live := (prepared_live k s).trans alive
  have path : c.Path s (decodedEvents (arguments k) s) (prepared k s) :=
    segment (args_ok k) start h.code live
  exact path.append (jump (jump_ok k) (.call _) pc (by cases k <;> decide)
    (path.keeps_code h.code) live ((transfer c.base k _ pc).2.2.2.2.1.trans live))

end Crypto.Kzg.Evaluate.ARM64
