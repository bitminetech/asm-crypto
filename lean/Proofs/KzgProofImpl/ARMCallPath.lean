import Proofs.KzgProofImpl.ARMFieldPair

namespace Crypto.Kzg.ProofImpl.ARM64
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
  | shift => exact fragments.shiftArgsOK
  | den => exact fragments.denArgsOK
  | batch => exact fragments.batchArgsOK
  | scale => exact fragments.scaleArgsOK

private theorem jump_ok (k : Site) : Crypto.Poly1305.ARM64.decodeAt wrapper (site k) =
    some (callAt (site k) (delta k)) := by
  cases k with
  | shift => exact fragments.shiftCallOK
  | den => exact fragments.denCallOK
  | batch => exact fragments.batchCallOK
  | scale => exact fragments.scaleCallOK

variable {c d : Context} {s t : State} {k : Site} {i : Nat}


theorem prepared_live (k : Site) (s : State) : (prepared k s).status = s.status := by
  cases k <;> simp only [prepared,arguments,shiftArgs_bytes,denArgs_bytes,batchArgs_bytes,scaleArgs_bytes] <;> rfl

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

end Crypto.Kzg.ProofImpl.ARM64
