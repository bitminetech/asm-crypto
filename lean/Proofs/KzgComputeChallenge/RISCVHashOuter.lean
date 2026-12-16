import Proofs.KzgComputeChallenge.RISCVHashPair
import Proofs.KzgChallenge.RISCVView

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay loaded decodeChunk ScheduledExecution)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)

/-- Place a scheduled instruction stream using the agreed bytes and
permissions of its linked image, including the final compressed fetch padding. -/
theorem outer_segment {b : Addr} {bytes : List (Array UInt8)} {s t out : CPU}
    {code : List Op} {events : List (List Access)} (serial : Replay bytes b s code events out)
    (scope : BorrowScope) (granted : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    (env : MemorySchedule scope.protected) (tick : Nat)
    (agree : BorrowAgreement scope.protected s t)
    (image : loaded bytes b s) (place : ChunkCodePlacement bytes b s.mem)
    (held : ∀ i < byteLength bytes + 2, scope.protected (b + BitVec.ofNat 64 i))
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (valid : (bytes.all fun bs => (decodeChunk bs).any validPoly) = true)
    (certificate : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m t events final actual ∧
      StateAgrees final actual ∧ SystemRegistersAgree m final ∧ BorrowAgreement scope.protected out actual := by
  have inCode (i : Nat) (inside : i < byteLength bytes) := held i (by omega)
  obtain ⟨actual, path, preserved⟩ := serial.scheduled env tick agree
    (fun e he a ha => within_scope (granted e he a ha)) inCode
  have exec := canExec_cells_eq s.mem t.mem b (byteLength bytes + 2)
    (fun i hi => agree.memory _ (held i hi))
  have actualCode : loaded bytes b t := by
    intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ (inCode i hi)).symm)).trans (image i hi)
  have actualPlace : ChunkCodePlacement bytes b t.mem := ⟨place.window, exec ▸ place.executable, place.packed⟩
  have keepExec (n : Nat) (u : CPU) (rights : u.mem.canExec b (byteLength bytes + 2) = true) :
      (env.advance n u).canExec b (byteLength bytes + 2) = true := by
    rw [← canExec_cells_eq u.mem _ b _ (fun i hi => env.preserves n u _ (held i hi))]
    exact rights
  have placed := path.placement actualCode actualPlace inCode keepExec
    (fun e he a ha data => data_window_of_scope (granted e he a ha) ram data)
  obtain ⟨final, ran, actualView, stable⟩ := path.to_sail placed valid certificate board view
  exact ⟨final, actual, ran, actualView, stable, preserved⟩

#print axioms outer_segment
end Crypto.Kzg.Challenge.RISCV64
