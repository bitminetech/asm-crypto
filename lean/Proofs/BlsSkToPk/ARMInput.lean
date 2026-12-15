import Proofs.BlsSkToPk.ARMLaunch
import Proofs.BlsSkToPk.Input

namespace Crypto.BlsSkToPk.ARM64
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
    change 2368 - 96 + 96 ≤ 2368
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  have delta := caller_outside_delta _ v p (fun hit => away (space.inside _ _ fits p hit))
  rw [space.saved_eq] at delta
  rw [h.memory]
  exact writeWords_outside _ _ _ 12 p delta

theorem Launched.key_eq (h : Launched base s t) (space : (layoutAt s).Good)
    (valid : (Crypto.BlsSkToPk.ARM64.input s).Valid) (apart : (Crypto.BlsSkToPk.ARM64.input s).Disjoint (layoutAt s).area) :
    key t = key s := by
  unfold key
  rw [h.input]
  apply digest_on _ valid
  intro p hit
  unfold Arm64.Memory.read8
  rw [h.outside space p (fun stack => apart p ⟨hit,stack⟩)]

end Crypto.BlsSkToPk.ARM64
