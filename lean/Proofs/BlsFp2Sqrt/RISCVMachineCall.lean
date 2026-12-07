import Proofs.BlsFp2Sqrt.RISCVScalarPublic

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment Replay fragment_replay)

def invokeCode (i : Site) : List Op := (site i).prepare ++ [(site i).call]

def invokeObservations (i : Site) (s : CPU) := observations (invokeCode i) s

theorem invoke_code (i : Site) : checkFragment riscvInstructions (site i).start (invokeCode i) = true := by
  fin_cases i <;> decide +kernel

private theorem invoke_grants (i : Site) (s : CPU) : DataGrants (invokeCode i) s := by
  fin_cases i <;> exact by repeat first | constructor | rfl

theorem invoke_run {base : Addr} {c : Invocation base} {s : CPU} (i : Site)
    (pc : s.pc = base + BitVec.ofNat 64 (site i).start) (pointers : Pointers c s)
    (ctx : Context c s) :
    Native c s (invokeObservations i s) (entered i s) ∧
      Context c (entered i s) ∧ Entered c i s (entered i s) := by
  have replay : Replay riscvInstructions base s (invokeObservations i s) (runDecoded (invokeCode i) s) :=
    fragment_replay (invoke_code i) pc (ctx.mapped.encoded .wrapper) (ctx.mapped.grants c .wrapper)
      (invoke_grants i s)
  have finish : runDecoded (invokeCode i) s = entered i s := by
    rw [invokeCode, run_append]
    rfl
  rw [finish] at replay
  exact ⟨.segment (i := .wrapper) ctx.mapped ctx.scopePermissions wrapper_sail replay, ctx.advance replay,
    enter_effect c i s pc pointers⟩

end Crypto.BlsFp2Sqrt.RISCV64
