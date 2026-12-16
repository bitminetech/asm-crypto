import Proofs.KzgComputeChallenge.RISCVHashWide

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Poly1305.RISCV64 (Op Replay loaded)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_exec view_mem)
open Crypto.Kzg.ComputeChallenge (Delegated)

theorem wide_fragment {image : Image} {base : Addr} {c : FullInvocation image base}
    (geo : c.Placement) {outer : BorrowScope} (wide : Delegated outer (scope image base c.cpu))
    (env : MemorySchedule outer.protected) (ram : ∀ p, outer.protected p → RAMWindow p 1)
    (i : Code) {s t out : CPU} {ops : List Op}
    {events : List (List Access)} (path : Replay (i.bytes image) (i.address image base) s ops events out)
    (frame : SharedFrame c s) (tick : Nat) (orig : CPU) (seen : s = view (scope image base c.cpu) orig)
    (agree : BorrowAgreement outer.protected orig t)
    {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m t) :
    ∃ restored final actual, ScalarRun env tick m t events final actual ∧ StateAgrees final actual ∧
      SystemRegistersAgree m final ∧ BorrowAgreement outer.protected restored actual ∧
      out = view (scope image base c.cpu) restored ∧
      ∀ p, ¬(scope image base c.cpu).exclusive p → restored.mem.cells p = orig.mem.cells p := by
  obtain ⟨code, place⟩ := placed_code geo frame i
  have held := c.held_image i
  obtain ⟨restored,serial,projected,off⟩ := restore_replay path orig seen
  have permission := path.borrowed_accesses (c.permissions.preserved frame.permissions)
  have grants := fun e he a ha => wide.widen (permission e he a ha)
  have code' : loaded (i.bytes image) (i.address image base) orig := by
    intro j hj
    rw [seen] at code
    exact (congrArg UInt8.ofBitVec (restricted_read8 (scope image base c.cpu) orig.mem _).symm).trans (code j hj)
  have place' : ChunkCodePlacement (i.bytes image) (i.address image base) orig.mem := by
    have exec := place.executable
    rw [seen,view_mem,restricted_exec held] at exec
    exact ⟨place.window,exec,place.packed⟩
  have lifted := fun j hj => wide.protects _ (held j hj)
  have segment :
      ∃ final actual, ScalarRun env tick m t events final actual ∧ StateAgrees final actual ∧
        SystemRegistersAgree m final ∧ BorrowAgreement outer.protected restored actual := by
    have window : ∀ p, outer.protected p → RAMWindow p 1 := by
      exact ram
    cases i
    · exact outer_segment serial _ grants env tick agree code' place' lifted window
        (wrapper_valid image) (sail_certificate image) board initial
    · exact outer_segment serial _ grants env tick agree code' place' lifted window
        Crypto.Kzg.FrFromDigest.RISCV64.wrapper_valid Crypto.Kzg.FrFromDigest.RISCV64.sail_certificate board initial
    · exact outer_segment serial _ grants env tick agree code' place' lifted window
        Crypto.Kzg.FrMul.RISCV64.operand_forms Crypto.Kzg.FrMul.RISCV64.sail_certificate board initial
  obtain ⟨final,actual,run,state,system,cells⟩ := segment
  exact ⟨restored,final,actual,run,state,system,cells,projected,off⟩

#print axioms wide_fragment
end Crypto.Kzg.Challenge.RISCV64
