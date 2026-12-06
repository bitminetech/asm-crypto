import Proofs.BlsSecretKey.RISCVSchedule
import Proofs.BlsSecretKey.RISCVSail

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (ScheduledExecution Op decodeChunk)
open Crypto.HMACSHA256.RISCV64 (SailTransfer)
open Crypto.Keccak256 (byteLength)

structure SailEnvironment {base : Addr} (call : Invocation base) where
  native : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement instructions base call.cpu.mem
  executable : ∀ tick cpu, cpu.mem.canExec base (byteLength instructions + 2) = true →
    (native.schedule.advance tick cpu).canExec base (byteLength instructions + 2) = true
  ram : ∀ p, (scope base call.cpu).protected p → RAMWindow p 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4200000 in
def sailTransfer : SailTransfer specification where
  Environment := SailEnvironment
  lower env := env.native
  execution := fun {_} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.native.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out native
    obtain ⟨_, _, _, _, _, checked, _, _, allowed⟩ := scheduled call env.native
    have trace := ScheduledExecution.events_eq native checked
    have facts := ScheduledExecution.placement native call.image env.placement call.code_held env.executable (by
      intro e he access ha kind
      exact data_window_of_scope (allowed e (trace ▸ he) access ha) env.ram kind)
    exact ScheduledExecution.to_sail native facts operand_forms sail_decode env.board env.initial

namespace bls_secret_key

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun run => run.1)

#print axioms equal
end bls_secret_key
end Crypto.BlsSecretKey.RISCV64
