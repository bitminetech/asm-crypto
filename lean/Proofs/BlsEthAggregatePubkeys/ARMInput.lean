import Proofs.BlsEthAggregatePubkeys.ARMLaunch

namespace Crypto.BlsEthAggregatePubkeys.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Baseline (Address)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Baseline (Region)

variable {base : Address} {s t : State}

theorem Launched.outside (h : Launched base s t) (space : (layoutAt s).Good)
    (p : Address) (away : ¬(layoutAt s).area.Contains p) : t.mem.cells p = s.mem.cells p := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    change 3408 - 96 + 96 ≤ 3408
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  have delta := caller_outside_delta _ v p (fun hit => away (space.inside _ _ fits p hit))
  rw [space.saved_eq] at delta
  rw [h.memory]
  exact writeWords_outside _ _ _ 12 p delta

end Crypto.BlsEthAggregatePubkeys.ARM64
