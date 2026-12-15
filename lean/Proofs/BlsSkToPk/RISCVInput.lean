import Proofs.BlsSkToPk.RISCVLaunch
import Proofs.BlsSkToPk.Input

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Baseline (Region)

variable {base : Addr} {s t : CPU}

theorem Launched.outside (h : Launched base s t) (space : (layoutAt s).Good)
    (p : Addr) (away : ¬(layoutAt s).area.Contains p) : t.mem.cells p = s.mem.cells p := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    change 2480 - 112 + 112 ≤ 2480
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  have delta := caller_outside_delta _ v p (fun hit => away (space.inside _ _ fits p hit))
  rw [space.saved_eq] at delta
  rw [h.memory,(save_effect s).memory]
  exact writeWords_outside _ _ _ 13 p (by exact Nat.le_trans (by decide : 13*8 ≤ 112) delta)

theorem Launched.key_eq (h : Launched base s t) (space : (layoutAt s).Good)
    (valid : (Crypto.BlsSkToPk.RISCV64.input s).Valid) (apart : (Crypto.BlsSkToPk.RISCV64.input s).Disjoint (layoutAt s).area) :
    key t = key s := by
  unfold key
  rw [h.input]
  apply digest_on _ valid
  intro p hit
  unfold Arm64.Memory.read8
  rw [h.outside space p (fun stack => apart p ⟨hit,stack⟩)]

end Crypto.BlsSkToPk.RISCV64
