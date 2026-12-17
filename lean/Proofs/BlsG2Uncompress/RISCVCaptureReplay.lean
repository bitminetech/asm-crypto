import Proofs.BlsG2Uncompress.RISCVHeaderLoadReplay
import Proofs.AES128CTR.RISCV64CallerData
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_fragment)
open Crypto.Poly1305.RISCV64 (CodeGrants callerEnter reservedStack savedOffset PublicFlow)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem capture_data (s : CPU)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 400 + savedOffset 400 slot) .double).permitted s.mem = true) :
    DataGrants capture s := by
  rw [capture, Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨Crypto.AES128CTR.RISCV64.caller_enter_data s 400 grant, ?_⟩
  apply DataGrants.no_memory
  decide +kernel

theorem capture_linked {base : Addr} (s : CPU)
    (pc : s.pc = base) (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 400 + savedOffset 400 slot) .double).permitted s.mem = true) :
    Replay base s (observations capture s) (execute capture s) := by
  apply fragment_replay capture_checked _ image entry (capture_data s grant)
  simpa using pc

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem capture_observations (s t : CPU) (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations capture s = observations capture t := by
  have same : PublicFlow [2#5] s t := ⟨pc, by
    intro r member
    have : r = 2#5 := by simpa using member
    subst r
    exact stack⟩
  exact (public_fragment (ops := capture) (selected := []) (by decide +kernel) same).1

theorem capture_paired {base : Addr} (s t : CPU) (pcS : s.pc = base) (pcT : t.pc = base)
    (stack : s.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (grantS : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 400 + savedOffset 400 slot) .double).permitted s.mem = true)
    (grantT : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack t 400 + savedOffset 400 slot) .double).permitted t.mem = true) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute capture s) ∧ Replay base t events (execute capture t) := by
  refine ⟨observations capture s, (by simp only [Crypto.AES128CTR.RISCV64.observations_length]; decide), capture_linked s pcS imageS entryS grantS, ?_⟩
  rw [capture_observations s t (pcS.trans pcT.symm) stack]
  exact capture_linked t pcT imageT entryT grantT

#print axioms capture_data
#print axioms capture_linked
#print axioms capture_observations
#print axioms capture_paired

end Crypto.BlsG2Uncompress.RISCV64
