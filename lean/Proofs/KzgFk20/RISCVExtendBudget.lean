import Proofs.KzgFk20.RISCVExtendInvoke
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

variable {base : Addr} {a : Call base} {env : Environment base a.cpu} {b : Call base} {other : Environment base b.cpu} {u out : CPU} {k : Nat} {es f : Trace} {m n : Machine}

set_option maxHeartbeats 5000000 in
theorem fk_entries (leftEnv : Environment base a.cpu) (rightEnv : Environment base b.cpu)
    (shared : PublicCall a b) :
    ∃ es m n u v, (Checked a leftEnv (startBound + Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 8192) es m u ∧ Prepared base a.cpu u) ∧
      (Checked b rightEnv (startBound + Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 8192) es n v ∧ Prepared base b.cpu v) := by
  obtain ⟨beforeA, mA, startA, firstA⟩ := a.ready.first_call leftEnv
  obtain ⟨beforeB, mB, startB, firstB⟩ := b.ready.first_call rightEnv
  have eq := firstA.nativeTrace.trans (shared.begin.trans firstB.nativeTrace.symm)
  subst beforeB
  have rootStack : (rootView base a.cpu).reg 2#5 = (rootView base b.cpu).reg 2#5 := by
    change (rootEntry base a.cpu).reg 2#5 = (rootEntry base b.cpu).reg 2#5
    rw [a.ready.root_entry_stack, b.ready.root_entry_stack, shared.stack]
  have rootDest : (rootView base a.cpu).reg 11#5 = (rootView base b.cpu).reg 11#5 := by
    change (rootEntry base a.cpu).reg 11#5 = (rootEntry base b.cpu).reg 11#5
    rw [a.ready.root_entry_destination, b.ready.root_entry_destination, shared.roots]
  have rootInput : (rootView base a.cpu).reg 10#5 = (rootView base b.cpu).reg 10#5 := by
    change (rootEntry base a.cpu).reg 10#5 = (rootEntry base b.cpu).reg 10#5
    rw [root_entry_order, root_entry_order]
  obtain ⟨_, _, roots, limit, pathA, pathB, resultA, resultB⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.bounded_roots a.ready.native_roots.borrowed b.ready.native_roots.borrowed rootStack rootInput rootDest
  obtain ⟨mRootA, midA, rootA⟩ := firstA.schedule_roots resultA pathA
  obtain ⟨mRootB, midB, rootB⟩ := firstB.schedule_roots resultB pathB
  exact ⟨_,_,_,_,_,start_checked firstA rootA limit,start_checked firstB rootB limit⟩

#print axioms fk_entries
end Crypto.Kzg.ExtendedCells.RISCV64
