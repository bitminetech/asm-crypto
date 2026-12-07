import Proofs.BlsG1Compress.RISCVLeafMemory
import Proofs.KzgChallenge.RISCVView

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay decodeChunk loaded)
open Crypto.Keccak256 (byteLength)

abbrev PolySailRun {P : Addr → Prop} (mem : Crypto.RISCV64.MemorySchedule P) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses mem

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4200000 in
/-- Replay a checked leaf segment at its actual linked image and the caller's schedule tick. -/
theorem leaf_retire {base : Addr} {c : Invocation base} {s t current : CPU} {ops : List Op}
    {events : List (List Access)} (i : Image) (path : Replay i.bytes (i.address base c.cpu) s ops events t)
    (ctx : Context c s) (env : c.Environment) (tick : Nat)
    (same : BorrowAgreement (scope base c.cpu).protected s current)
    (valid : (i.bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (certificate : ∀ (m : Machine) n, DecodeProfile m → n < i.bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk i.bytes m n)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ m out, PolySailRun env.schedule tick machine current events m out ∧ StateAgrees m out ∧
      SystemRegistersAgree machine m ∧ BorrowAgreement (scope base c.cpu).protected t out := by
  have held (j : Nat) (fit : j < byteLength i.bytes + 2) := code_held c i j fit
  have authority := path.borrowed_accesses ctx.authority
  obtain ⟨out, scheduled, related⟩ := path.scheduled env.schedule tick same
    (fun e he a ha => within_scope (authority e he a ha)) (fun j h => held j (by omega))
  have image : loaded i.bytes (i.address base c.cpu) current := by
    intro j fits
    have cell := same.memory _ (held j (by omega))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell.symm)).trans (ctx.loaded i j fits)
  have executable : current.mem.canExec (i.address base c.cpu) (byteLength i.bytes + 2) = true := by
    have keep (j : Nat) (fits : j < byteLength i.bytes + 2) := same.memory _ (held j fits)
    exact (canExec_cells_eq _ _ _ _ keep).symm.trans (ctx.executable i)
  have place : ChunkCodePlacement i.bytes (i.address base c.cpu) current.mem :=
    ⟨(c.placement i).window, executable, (c.placement i).packed⟩
  have checked := scheduled.placement image place (fun j h => held j (by omega)) (env.executable i)
    (fun e he a ha kind => data_window_of_scope (authority e he a ha) env.ram kind)
  obtain ⟨m, retired, final, stable⟩ := scheduled.to_sail checked valid certificate board state
  exact ⟨m, out, retired, final, stable, related⟩

end Crypto.BlsG1Compress.RISCV64
