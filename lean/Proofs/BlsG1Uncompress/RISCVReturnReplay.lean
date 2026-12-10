import Proofs.BlsG1Uncompress.RISCVParserStatusReplay
import Proofs.BlsG1Uncompress.RISCVReturn

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow callerLeave savedOffset scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def finishOffset (ok : Bool) : Nat := if ok then 0x1aa else 0x1ca

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finish_checked (ok : Bool) : checkFragment (finishOffset ok) (finish ok) = true := by
  cases ok <;> decide +kernel

theorem finish_data (ok : Bool) (s : CPU)
    (reads : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 208 slot) .double).permitted s.mem = true) :
    DataGrants (finish ok) s := by
  change (((statusOp ok).accesses s).drop 1).all (Access.permitted s.mem) = true ∧
    DataGrants ((callerLeave 208).map Op.core) ((statusOp ok).step s)
  constructor
  · cases ok <;> rfl
  · apply Crypto.AES128CTR.RISCV64.caller_leave_data
    intro slot member
    have sp : ((statusOp ok).step s).reg 2#5 = s.reg 2#5 := by
      rw [status_effect]
      simp (config := {decide := true}) [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    have mem : ((statusOp ok).step s).mem = s.mem := by rw [status_effect]; rfl
    rw [sp, mem]
    exact reads slot member

theorem finish_linked {base : Addr} (ok : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (finishOffset ok)) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s)
    (reads : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 208 slot) .double).permitted s.mem = true) :
    Replay base s (observations (finish ok) s) (returned ok s) :=
  fragment_replay (finish_checked ok) pc image entry (finish_data ok s reads)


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
    (pcS : s.pc = base + BitVec.ofNat 64 (finishOffset ok))
    (pcT : t.pc = base + BitVec.ofNat 64 (finishOffset ok))
    (stack : s.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 208 slot) .double).permitted s.mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 208 slot) .double).permitted t.mem = true) :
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

end Crypto.BlsG1Uncompress.RISCV64
