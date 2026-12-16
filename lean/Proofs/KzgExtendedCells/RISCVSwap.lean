import Proofs.KzgExtendedCells.RISCVStage
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.RISCV64 (memoryEvent)

attribute [local irreducible] Crypto.KzgBitReversal.RISCV64.callCode
attribute [local irreducible] Crypto.KzgBitReversal.RISCV64.invocationCode
theorem rev_use (base : Addr) (s : CPU) :
    ∀ p, (reverseScope base s).exclusive p → (scope base s).exclusive p :=
  fun _ hit => .inr (.inr (.inl hit))

variable {base : Addr} {a : Call base} {env : Environment base a.cpu} {b : Call base} {other : Environment base b.cpu} {u out : CPU} {k : Nat} {es f : Trace} {m n : Machine}

theorem reverse_pair {v : CPU} (shared : PublicCall a b)
    (p : Checked a env k es m u) (q : Checked b other k es n v)
    (left : AfterFft base a.cpu u) (right : AfterFft base b.cpu v) :
    ∃ events j l x y, Checked a env (k + 6 + (2 + Crypto.KzgBitReversal.RISCV64.stepBound 13 32)) events j x ∧
      Checked b other (k + 6 + (2 + Crypto.KzgBitReversal.RISCV64.stepBound 13 32)) events l y ∧
      Transformed base a.cpu x ∧ Transformed base b.cpu y := by
  obtain ⟨mA,entryA,enterA,startA⟩ := AfterFft.turn a.ready env es.length (env.board.of_system p.system) p.state left
  obtain ⟨mB,entryB,enterB,startB⟩ := AfterFft.turn b.ready other es.length (other.board.of_system q.system) q.state right
  have pathA := p.step enterA (j := 6) rfl
  have pathB := q.step enterB (j := 6) rfl
  let tick := (es ++ reversalTrace base).length
  obtain ⟨revA,j,x,bitA⟩ := startA.run_reversal a.ready env tick mA (env.board.of_system pathA.system) pathA.state
  obtain ⟨revB,l,y,bitB⟩ := startB.run_reversal b.ready other tick mB (other.board.of_system pathB.system) pathB.state
  have sameBit : Crypto.Poly1305.RISCV64.PublicFlow Crypto.KzgBitReversal.RISCV64.entryPublic
      (Crypto.KzgBitReversal.RISCV64.entered entryA) (Crypto.KzgBitReversal.RISCV64.entered entryB) := by
    let left := startA.native_reversal a.ready
    let right := startB.native_reversal b.ready
    obtain ⟨_, pcA, regA, nA, dA⟩ := Crypto.KzgBitReversal.RISCV64.entered_state entryA
    obtain ⟨_, pcB, regB, nB, dB⟩ := Crypto.KzgBitReversal.RISCV64.entered_state entryB
    refine ⟨?_, ?_⟩
    · rw [pcA, pcB, show entryA.pc = reversalBase base from left.pc, show entryB.pc = reversalBase base from right.pc]
    intro r member
    simp only [Crypto.KzgBitReversal.RISCV64.entryPublic, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
      exact startA.link.trans startB.link.symm
    · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
      exact (startA.dest).trans (shared.destination.trans (startB.dest).symm)
    · rw [nA, nB]
      exact left.lengthArg.trans right.lengthArg.symm
    · rw [dA, dB]
      exact left.sizeArg.trans right.sizeArg.symm
  have sameReverse : revA = revB := by
    open Crypto.KzgBitReversal.RISCV64 Crypto.Poly1305.RISCV64 in
    rw [bitA.nativeTrace, bitB.nativeTrace, callCode, Crypto.Poly1305.RISCV64.observations_append, Crypto.Poly1305.RISCV64.observations_append, enter_trace, enter_trace]
    rw [show entryA.pc = reversalBase base from (startA.native_reversal a.ready).pc,
      show entryB.pc = reversalBase base from (startB.native_reversal b.ready).pc,
      startA.order, startB.order,
      startA.stride, startB.stride]
    exact congrArg (_ ++ ·) (invocation_trace 13 32 sameBit)
  subst revB
  refine ⟨_,j,l,x,y,pathA.add (.reverse pathA.path startA bitA) ?_ bitA.bound bitA.alive bitA.system,
    pathB.add (.reverse pathB.path startB bitB) ?_ bitB.bound bitB.alive bitB.system,
    startA.transformed a.ready bitA,startB.transformed b.ready bitB⟩
  · exact fun e h q t => include_access (reverse_protected base a.cpu) (rev_use base a.cpu) (bitA.access e h q t)
  · exact fun e h q t => include_access (reverse_protected base b.cpu) (rev_use base b.cpu) (bitB.access e h q t)

end Crypto.Kzg.ExtendedCells.RISCV64
