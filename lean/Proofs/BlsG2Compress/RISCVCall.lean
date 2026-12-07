import Proofs.BlsG2Compress.RISCVContext

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.BlsFp2Sgn0.RISCV64 (execute_append)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)

private theorem call_grants (child : Callee) (s : CPU) : DataGrants child.segment s := by
  cases child <;> exact ⟨rfl, rfl, rfl, trivial⟩

theorem actual_call (child : Callee) (s : CPU) : Crypto.P256.ModAdd.RISCV64.execute child.segment s = entered child s := by
  change Crypto.BlsFp2Sgn0.RISCV64.execute child.segment s = _
  rw [Callee.segment, execute_append]
  rfl

theorem call_replay {base : Addr} {c : Invocation base} {s : CPU} (child : Callee)
    (here : Cursor base c.cpu s (child.offset-child.argumentBytes)) (ctx : Context c s) :
    Replay riscvInstructions base s (observations child.segment s) (entered child s) := by
  have run := fragment_replay (wrapper_calls child) here.pc (ctx.loaded .wrapper) (ctx.code_grant .wrapper)
    (call_grants child s)
  rw [actual_call] at run
  exact run

def affineEntry (s : CPU) := entered .affine (headEnd s)

theorem affine_entry {base : Addr} (c : Invocation base) : Context c (affineEntry c.cpu) := by
  have ready := (context_initial c).advance (head_replay c)
  exact ready.advance (call_replay .affine (head_cursor c) ready)

end Crypto.BlsG2Compress.RISCV64
