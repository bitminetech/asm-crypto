import Models.KzgChallengeProfiles
import Proofs.Poly1305.RISCV64SailSchedule
import Models.RISCV64SailDecodePoly

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Crypto.Kzg.Challenge.RISCV64.Qualified

open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.Kzg.Challenge.Profiles
open Crypto.Poly1305.RISCV64 (Op decodeChunk execute scalar ScheduledExecution SailScheduleFacts)

def guardCode : List Op :=
  [scalar (.load .double 5 12 0) 4,
   .core (.core (.lui 6 0x20000)),
   scalar (.addi 6 6 168) 4,
   scalar (.branch .ltu 5 6 166) 4]

def guardChunks (image : Linked) : List (Array UInt8) :=
  ([28, 32, 36, 40] : List Nat).map fun off => image.instructions.extract off (off + 4)

def statusChunk (image : Linked) : Array UInt8 := image.instructions.extract 206 208

def guardDecoded (image : Linked) : Prop :=
  (guardChunks image).mapM decodeChunk = some guardCode ∧
    decodeChunk (statusChunk image) = some (scalar (.addi 10 0 1) 2)

theorem probe_guard_decoded : guardDecoded linux_riscv64_probe := by unfold guardDecoded; decide +kernel
theorem runner_guard_decoded : guardDecoded linux_riscv64_runner := by unfold guardDecoded; decide +kernel

theorem guard_effect (s : CPU) :
    let out := execute guardCode s
    out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.pc = s.pc + (if (s.mem.read64 (s.reg 12#5)).toNat < 131240 then 178#64 else 16#64) := by
  simp (config := {decide := true}) [execute, guardCode, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load]
  simp (config := {decide := true}) [CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc,
    Crypto.RISCV64.Branch.taken, BitVec.ult]
  split <;> simp (config := {decide := true})

open Crypto.RISCV64.SailPort

theorem guard_sail_decode (machine : RegisterMachine) (profile : DecodeProfile machine)
    (index : Nat) (within : index < (guardChunks linux_riscv64_runner).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (guardChunks linux_riscv64_runner) machine index := by
  change index < 4 at within
  interval_cases index
  · sail_decode32 (0x00063283#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[0]!)
  · sail_decode32 (0x00020337#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[1]!)
  · sail_decode32 (0x0a830313#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[2]!)
  · sail_decode32 (0x0a62e363#32) in machine under profile as polyInstruction
      agrees (decodeChunk (guardChunks linux_riscv64_runner)[3]!)

theorem probe_guard_sail_decode (machine : RegisterMachine) (profile : DecodeProfile machine)
    (index : Nat) (within : index < (guardChunks linux_riscv64_probe).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (guardChunks linux_riscv64_probe) machine index := by
  have exactBytes : guardChunks linux_riscv64_probe = guardChunks linux_riscv64_runner := by decide +kernel
  rw [exactBytes] at within ⊢
  exact guard_sail_decode machine profile index within


theorem guard_sail_schedule {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {start initial final : CPU} {events : List (List Access)}
    (path : ScheduledExecution (guardChunks linux_riscv64_runner) start.pc env tick initial guardCode events final)
    (facts : SailScheduleFacts (guardChunks linux_riscv64_runner) start.pc env tick initial guardCode)
    {machine : Machine} (board : ScalarBoard machine) (view : StateAgrees machine initial) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick machine initial events actual final ∧
      StateAgrees actual final ∧ SystemRegistersAgree machine actual := by
  apply path.to_sail facts (by decide +kernel) _ board view
  intro m index profile within
  exact guard_sail_decode m profile index within


#print axioms guard_effect
#print axioms guard_sail_schedule

end Crypto.Kzg.Challenge.RISCV64.Qualified
