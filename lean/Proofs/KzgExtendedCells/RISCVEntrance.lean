import Proofs.KzgExtendedCells.RISCVHistory
import Proofs.KzgDomain.Qualified.RISCVRootPublic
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

theorem include_access {parent child : BorrowScope} {e : AccessEvent}
    (read : ∀ p, child.protected p → parent.protected p) (write : ∀ p, child.exclusive p → parent.exclusive p)
    (rights : CallAccess child e) : CallAccess parent e :=
  ⟨fun p h => read p (rights.1 p h), fun p h => write p (rights.2.1 p h), rights.2.2.1, rights.2.2.2⟩


open Crypto.HMACSHA256.RISCV64 (spillEvents prologueEvents FrameSlot frameSlots)

private theorem spill_length (pc sp : Addr) (slots : List FrameSlot) :
    (spillEvents .key true sp pc slots).length = slots.length := by
  induction slots generalizing pc with
  | nil => rfl
  | cons slot tail ih => simp only [spillEvents,List.length_cons,ih]

def startBound := ((frameSlots.length + 1) + 6) + 8 * 16384 + 5

theorem root_count (base : Addr) (s : CPU) : (rootTrace base s).length = startBound := by
  simp only [rootTrace,frontTrace,enterTrace,prologueEvents,List.length_append,List.length_cons,
    List.length_nil,pad_length,spill_length,rootsTrace,startBound]
  all_goals rfl

variable {base : Addr} {a : Call base} {env : Environment base a.cpu} {b : Call base} {other : Environment base b.cpu} {u out : CPU} {k : Nat} {es f : Trace} {m n : Machine}

theorem PublicCall.begin (shared : PublicCall a b) : rootTrace base a.cpu = rootTrace base b.cpu := by
  simp only [rootTrace,frontTrace,coeff,poly,shared.stack,shared.input,shared.destination]

theorem start_checked {before roots : Trace} {entry : CPU}
      (first : FirstCall a.ready env before m entry)
      (root : RootsRun a.ready env before m entry roots n u)
      (limit : roots.length ≤ k) :
    Checked a env (startBound+k) (before ++ roots) n u ∧ Prepared base a.cpu u := by
  refine ⟨⟨.start first root,
    accesses_append (a := a) first.access ?_,?_,root.alive,first.stable.trans root.stable⟩,root.prepared first⟩
  · exact fun e hit q seen => include_access a.ready.root_protected a.ready.root_use (root.accesses e hit q seen)
  · rw [List.length_append,first.nativeTrace,root_count]
    exact Nat.add_le_add_left limit _

theorem entry (a : Call base) (env : Environment base a.cpu) :
    ∃ es n u, Checked a env (startBound + Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 8192) es n u ∧
      Prepared base a.cpu u := by
  obtain ⟨before,m,start,first⟩ := a.ready.first_call env
  obtain ⟨roots,n,u,root,bound⟩ := first.run_roots
  exact ⟨_,_,_,start_checked first root bound⟩

set_option maxHeartbeats 5000000 in
theorem entries (leftEnv : Environment base a.cpu) (rightEnv : Environment base b.cpu)
    (shared : PublicCall a b) :
    ∃ k es m n u v, (Checked a leftEnv k es m u ∧ Prepared base a.cpu u) ∧
      (Checked b rightEnv k es n v ∧ Prepared base b.cpu v) := by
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
  obtain ⟨_, _, roots, pathA, pathB, resultA, resultB⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.paired_with_results a.ready.native_roots.borrowed b.ready.native_roots.borrowed rootStack rootInput rootDest
  obtain ⟨mRootA, midA, rootA⟩ := firstA.schedule_roots resultA pathA
  obtain ⟨mRootB, midB, rootB⟩ := firstB.schedule_roots resultB pathB
  exact ⟨_,_,_,_,_,_,start_checked firstA rootA le_rfl,start_checked firstB rootB le_rfl⟩

end Crypto.Kzg.ExtendedCells.RISCV64
