import Proofs.KzgCellChallenge.RISCVCopyReplay
import Proofs.Poly1305.RISCV64AeadSailSchedule

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay loaded decodeChunk ScheduledExecution)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)

/-- Place a scheduled instruction stream using the agreed bytes and
permissions of its linked image, including the final compressed fetch padding. -/
theorem schedule_segment {image : Image} {b : Addr} {s t out : CPU}
    {code : List Op} {events : List (List Access)} (serial : Replay image.chunks b s code events out)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem)
    (env : MemorySchedule scope.protected) (tick : Nat)
    (agree : BorrowAgreement scope.protected s t)
    (codeLoaded : loaded image.chunks b s) (place : ChunkCodePlacement image.chunks b s.mem)
    (held : ∀ i < byteLength image.chunks + 2, scope.protected (b + BitVec.ofNat 64 i))
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m t events final actual ∧
      StateAgrees final actual ∧ SystemRegistersAgree m final ∧ BorrowAgreement scope.protected out actual := by
  have granted := serial.borrowed_accesses permissions
  have inCode (i : Nat) (inside : i < byteLength image.chunks) := held i (by omega)
  obtain ⟨actual, path, preserved⟩ := serial.scheduled env tick agree
    (fun e he a ha => within_scope (granted e he a ha)) inCode
  have exec := canExec_cells_eq s.mem t.mem b (byteLength image.chunks + 2)
    (fun i hi => agree.memory _ (held i hi))
  have actualCode : loaded image.chunks b t := by
    intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ (inCode i hi)).symm)).trans (codeLoaded i hi)
  have actualPlace : ChunkCodePlacement image.chunks b t.mem := ⟨place.window, exec ▸ place.executable, place.packed⟩
  have keepExec (n : Nat) (u : CPU) (rights : u.mem.canExec b (byteLength image.chunks + 2) = true) :
      (env.advance n u).canExec b (byteLength image.chunks + 2) = true := by
    rw [← canExec_cells_eq u.mem _ b _ (fun i hi => env.preserves n u _ (held i hi))]
    exact rights
  have placed := path.placement actualCode actualPlace inCode keepExec
    (fun e he a ha data => data_window_of_scope (granted e he a ha) ram data)
  obtain ⟨final, ran, actualView, stable⟩ := path.to_sail placed (wrapper_valid image) (sail_certificate image) board view
  exact ⟨final, actual, ran, actualView, stable, preserved⟩

end Crypto.Kzg.CellChallenge.RISCV64
