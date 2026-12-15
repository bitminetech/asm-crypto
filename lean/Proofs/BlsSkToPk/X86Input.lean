import Proofs.BlsSkToPk.X86Launch
import Proofs.BlsSkToPk.Input

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Baseline (Region)

variable {base : Val} {s t : Cpu}

theorem Launched.outside (h : Launched base s t) (space : (layoutAt s).Good)
    (p : Val) (away : ¬(layoutAt s).area.Contains p) : (Crypto.X86_64.byteView t.mem).read8 p = (Crypto.X86_64.byteView s.mem).read8 p := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    change 2264 - 48 + 48 ≤ 2264
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  have delta := caller_outside_delta _ v p (fun hit => away (space.inside _ _ fits p hit))
  rw [space.saved_eq] at delta
  rw [h.memory]
  have slot : (layoutAt s).part 1880 8 = (⟨(layoutAt s).low - 8#64,8⟩ : Region) := by
    unfold Stack.part Stack.area Stack.bytes Stack.low Crypto.HMACSHA256.stackRegion
      Crypto.HMACSHA256.regionSlice layoutAt
    congr 1
    bv_omega
  have sd := caller_outside_delta _ (space.extent 1880 8 (by change 1880 + 8 ≤ 2264; decide)) p
    (fun hit => away (space.inside 1880 8 (by change 1880 + 8 ≤ 2264; decide) p hit))
  rw [slot] at sd
  change ((pushedMemory s 6).writeSize .q _ _).read p = s.mem.read p
  rw [Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ sd,
    ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry]
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p delta

theorem Launched.key_eq (h : Launched base s t) (space : (layoutAt s).Good)
    (valid : (Crypto.BlsSkToPk.X86_64.input s).Valid) (apart : (Crypto.BlsSkToPk.X86_64.input s).Disjoint (layoutAt s).area) :
    key t = key s := by
  unfold key
  rw [h.input]
  apply digest_on _ valid
  intro p hit
  exact h.outside space p (fun stack => apart p ⟨hit,stack⟩)

end Crypto.BlsSkToPk.X86_64
