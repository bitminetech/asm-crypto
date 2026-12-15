import Proofs.BlsAggregateKeys.ARMPrefix

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Address)

def transferTrace (s : State) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => transferTrace s n ++ decodedEvents repeatPair (copied s n)

theorem transfer_path (base : Address) (s : State)
    (code : (wrapper base).CodeLoaded s.mem) (pc : s.pc = base + 184#64)
    (live : s.status = .Running)
    (proved : ∀ i ≤ 9, Copied s (copied s i) i) (n : Nat) (bound : n ≤ 9) :
    LinkedExecution (imageAt base) s (transferTrace s n) (copied s n) := by
  induction n with
  | zero => exact .nil _ live
  | succ n ih =>
    have path := ih (by omega)
    have atLoop : (copied s n).pc = base + 184#64 := by
      rw [(proved n (by omega)).pc,if_neg (by omega : n ≠ 9),pc]
    have ready := (proved (n+1) bound).live.trans live
    exact path.append (segment copy_sites.2 atLoop (path.keeps_code code) ready)

end Crypto.BlsAggregateKeys.ARM64
