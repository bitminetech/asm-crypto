import Proofs.BlsPairingCheck.ARMLinked
import Proofs.BlsMillerLoop.ARMReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted decodeAt fragment_replay)
open Crypto.ARM64.Linked (Operation replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12CyclotomicPow.ARM64 (observed)

attribute [local irreducible] Arm64.Program.fetch Arm64.Program.fetchMem

theorem wrapper_step {base : Word} {s : Arm64.State} {offset : Nat} {op : Arm64.Instr}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (live : s.status = .Running) (loaded : (program base).CodeLoaded s.mem)
    (decode : decodeAt program offset = some op) (allowed : Operation op)
    (after : (execute op s).status = .Running) :
    Path base s [instructionObservation op s] (execute op s) := by
  have site : (program base).fetch s.pc = some op := by
    have atSite : (s.pc - base).toNat = offset := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    unfold Arm64.Program.fetch
    change (((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rwa [atSite]
  exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := programAt base)
    (routine := .wrapper) allowed live (by simpa only [programAt] using site)
    (by simpa only [programAt] using loaded_fetch_of_fetch loaded site) (.nil _ after)

theorem fragment_exact {base : Word} {s : Arm64.State} {offset : Nat} {ops : List Arm64.Instr}
    (load : (program base).CodeLoaded s.mem) (checked : checkStraightLine program offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (live : (runDecoded ops s).status = .Running) :
    Path base s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, trace⟩ := fragment_replay checked pc load live
  have exactEvents := observed trace
  rw [← exactEvents]
  exact replay_linked (imageAt := programAt base) (routine := .wrapper)
    (by simpa only [programAt] using trace) (checkStraightLine_permitted checked)

#print axioms wrapper_step
#print axioms fragment_exact

end Crypto.BlsPairingCheck.ARM64
