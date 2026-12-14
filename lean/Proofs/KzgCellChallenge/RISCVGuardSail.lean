import Proofs.KzgCellChallenge.RISCVReject
import Proofs.Poly1305.RISCV64SailSchedule
import Models.RISCV64SailDecodePoly

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Crypto.Kzg.CellChallenge.RISCV64.Qualified

open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.Kzg.CellChallenge.Profiles
open Crypto.Poly1305.RISCV64 (Op decodeChunk execute ScheduledExecution SailScheduleFacts)

open Crypto.RISCV64.SailPort

theorem guard_sail_decode (machine : RegisterMachine) (profile : DecodeProfile machine)
    (index : Nat) (within : index < (guardChunks linux_riscv64_runner).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (guardChunks linux_riscv64_runner) machine index := by
  change index < 17 at within
  interval_cases index
  · sail_decode32 (0x00053283#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[0]!)
  · sail_decode32 (0x01053303#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[1]!)
  · sail_decode32 (0x03000393#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[2]!)
  · sail_decode32 (0x027282b3#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[3]!)
  · sail_decode16 (0x6385#16) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[4]!)
  · sail_decode32 (0x84038393#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[5]!)
  · sail_decode32 (0x02730333#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[6]!)
  · sail_decode16 (0x929a#16) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[7]!)
  · sail_decode32 (0x07028293#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[8]!)
  · sail_decode32 (0x0005b303#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[9]!)
  · sail_decode16 (0x83aa#16) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[10]!)
  · sail_decode16 (0x8532#16) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[11]!)
  · sail_decode32 (0x00858613#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[12]!)
  · sail_decode16 (0x859e#16) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[13]!)
  · sail_decode32 (0x00537963#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[14]!)
  · sail_decode16 (0x4505#16) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[15]!)
  · sail_decode16 (0x8082#16) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[16]!)

theorem probe_guard_sail_decode (machine : RegisterMachine) (profile : DecodeProfile machine)
    (index : Nat) (within : index < (guardChunks linux_riscv64_probe).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (guardChunks linux_riscv64_probe) machine index := by
  have exactBytes : guardChunks linux_riscv64_probe = guardChunks linux_riscv64_runner := by decide +kernel
  rw [exactBytes] at within ⊢
  exact guard_sail_decode machine profile index within


theorem guard_sail_schedule {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {start initial final : CPU} {events : List (List Access)}
    (path : ScheduledExecution (guardChunks linux_riscv64_runner) start.pc env tick initial checkOps events final)
    (facts : SailScheduleFacts (guardChunks linux_riscv64_runner) start.pc env tick initial checkOps)
    {machine : Machine} (board : ScalarBoard machine) (view : StateAgrees machine initial) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick machine initial events actual final ∧
      StateAgrees actual final ∧ SystemRegistersAgree machine actual := by
  apply path.to_sail facts (by decide +kernel) _ board view
  intro m index profile within
  exact guard_sail_decode m profile index within


#print axioms guard_effect
#print axioms guard_sail_schedule

end Crypto.Kzg.CellChallenge.RISCV64.Qualified
