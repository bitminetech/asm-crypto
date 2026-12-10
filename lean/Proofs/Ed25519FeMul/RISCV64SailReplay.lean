import Proofs.Ed25519FeMul.RISCV64Public
import Proofs.RISCV64.Generated.SailEd25519FeMulDecode
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.Ed25519.FeMul.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op ScheduledExecution decodeChunk SailScheduleFacts)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem sail_valid : (instructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem sail_decode (m : Machine) (i : Nat) (profile : DecodeProfile m) (inside : i < instructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk instructions m i := by
  have complete := ed25519femulDecodeStartsComplete
  simp only [Option.some.injEq] at complete
  apply ed25519femulDecodeAtStarts m profile i
  rw [← complete]
  exact List.mem_range.mpr inside

theorem sail_replay {base : Addr} {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {s out : CPU} {events : List (List Access)}
    (path : ScheduledExecution instructions base env tick s program events out)
    (facts : SailScheduleFacts instructions base env tick s program)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual :=
  path.to_sail facts sail_valid sail_decode board view

end Crypto.Ed25519.FeMul.RISCV64
