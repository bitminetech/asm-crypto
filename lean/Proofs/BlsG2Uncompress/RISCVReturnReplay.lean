import Proofs.BlsG2Uncompress.RISCVStatusReplay
import Proofs.AES128CTR.RISCV64CallerData
import Proofs.BlsG2Uncompress.RISCVReturn

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow callerLeave savedOffset scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem finish_data (ok : Bool) (s : CPU)
    (reads : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 400 slot) .double).permitted s.mem = true) :
    DataGrants (finish ok) s := by
  change (((statusOp ok).accesses s).drop 1).all (Access.permitted s.mem) = true ∧
    DataGrants (leave.map Op.core) ((statusOp ok).step s)
  constructor
  · cases ok <;> rfl
  · have exposed (slot) (member : slot ∈ frameSlots) :
        (Access.read (((statusOp ok).step s).reg 2#5 + savedOffset 400 slot) .double).permitted
          ((statusOp ok).step s).mem = true := by
      have sp : ((statusOp ok).step s).reg 2#5 = s.reg 2#5 := by
        rw [status_effect]
        simp (config := {decide := true}) [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
      have mem : ((statusOp ok).step s).mem = s.mem := by rw [status_effect]; rfl
      rw [sp, mem]
      exact reads slot member
    have narrow := Crypto.AES128CTR.RISCV64.caller_leave_data _ 400 exposed
    rw [callerLeave, List.map_append, Crypto.AES128CTR.RISCV64.data_grants_append] at narrow
    rw [leave, List.map_append, Crypto.AES128CTR.RISCV64.data_grants_append]
    exact ⟨narrow.1, rfl, rfl, True.intro⟩

theorem finish_linked {base : Addr} (ok : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (returnOffset ok)) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s)
    (reads : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 400 slot) .double).permitted s.mem = true) :
    Replay base s (observations (finish ok) s) (returned ok s) :=
  fragment_replay (return_checked ok) pc image entry (finish_data ok s reads)


def finishRet : Op := .core (scalar .ret 2)
def finishPrefix (ok : Bool) : List Op := (finish ok).dropLast

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finish_split (ok : Bool) : finish ok = finishPrefix ok ++ [finishRet] := by cases ok <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finish_observations (ok : Bool) (s t : CPU) (same : PublicFlow [0#5, 2#5] s t) :
    observations (finish ok) s = observations (finish ok) t := by
  rw [finish_split ok]
  exact public_final_fetch (ops := finishPrefix ok) (last := finishRet) (known := [0#5, 2#5])
    (by cases ok <;> decide +kernel) same (by intro u; rfl)

theorem finish_paired {base : Addr} (ok : Bool) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 (returnOffset ok))
    (pcT : t.pc = base + BitVec.ofNat 64 (returnOffset ok))
    (stack : s.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 400 slot) .double).permitted s.mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 400 slot) .double).permitted t.mem = true) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (returned ok s) ∧ Replay base t events (returned ok t) := by
  have same : PublicFlow [0#5, 2#5] s t := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
    · exact stack
  refine ⟨observations (finish ok) s, (by cases ok <;> rw [Crypto.AES128CTR.RISCV64.observations_length] <;> decide), finish_linked ok s pcS imageS entryS readsS, ?_⟩
  rw [finish_observations ok s t same]
  exact finish_linked ok t pcT imageT entryT readsT

#print axioms finish_data
#print axioms finish_linked
#print axioms finish_split
#print axioms finish_observations
#print axioms finish_paired

end Crypto.BlsG2Uncompress.RISCV64
