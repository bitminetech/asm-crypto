import Proofs.KzgExtendedCells.X86History
import Proofs.KzgDomain.Qualified.X86RootPublic
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read abiPlatform)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack framed_pc)
open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.X86_64 (Event)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.X86_64 (ReportedAccess)

theorem include_access {parent child : BorrowScope} {e : AccessEvent}
    (read : ∀ p, child.protected p → parent.protected p) (write : ∀ p, child.exclusive p → parent.exclusive p)
    (rights : CallAccess child e) : CallAccess parent e :=
  ⟨fun p h => read p (rights.1 p h), fun p h => write p (rights.2.1 p h), rights.2.2.1, rights.2.2.2⟩


def startBound := (enterTrace 0 0).length + 5 * 16384 + 4

theorem root_count (base : Val) (s : Cpu) : (rootTrace base s).length = startBound := by
  rw [rootTrace,frontTrace,List.length_append,List.length_append,pad_length]
  rfl

variable {profile : Profile} {base : Val} {a : Call profile base} {env : Environment a.ready} {b : Call profile base} {other : Environment b.ready} {u out : Cpu} {k : Nat} {es f : Trace}

theorem PublicCall.begin (shared : PublicCall a b) : rootTrace base a.cpu = rootTrace base b.cpu := by
  simp only [rootTrace,frontTrace,coeff,poly,shared.stack,shared.input,shared.destination]

theorem start_checked {before roots : Trace} {mem : Mem}
      (first : FirstCall a.ready env before mem)
      (root : RootsRun a.ready env before.length mem roots u)
      (limit : roots.length ≤ k) :
    Checked a env (startBound+k) (before ++ roots) u ∧ Prepared profile base a.cpu u := by
  refine ⟨⟨.start first root,
    accesses_append (a := a) first.access ?_,?_⟩,root.prepared first⟩
  · exact fun e hit => include_access a.ready.root_protected a.ready.root_exclusive (root.access e hit)
  · rw [List.length_append,first.tracePublic,root_count]
    exact Nat.add_le_add_left limit _

theorem entry (a : Call profile base) (env : Environment a.ready) :
    ∃ es u, Checked a env (startBound + Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stepBound 8192) es u ∧
      Prepared profile base a.cpu u := by
  obtain ⟨before,m,first⟩ := a.ready.first_call env
  obtain ⟨u,roots,root,bound⟩ := a.ready.run_roots env before.length m first.cells
  exact ⟨_,_,start_checked first root bound⟩

set_option maxHeartbeats 5000000 in
theorem entries (leftEnv : Environment a.ready) (rightEnv : Environment b.ready)
    (shared : PublicCall a b) :
    ∃ k es u v, (Checked a leftEnv k es u ∧ Prepared profile base a.cpu u) ∧
      (Checked b rightEnv k es v ∧ Prepared profile base b.cpu v) := by
  obtain ⟨firstA, memoryA, enterA⟩ := a.ready.first_call leftEnv
  obtain ⟨firstB, memoryB, enterB⟩ := b.ready.first_call rightEnv
  have sameBefore := enterA.tracePublic.trans (shared.begin.trans enterB.tracePublic.symm)
  subst firstB
  have sameStack := a.ready.root_entry_stack.trans ((congrArg (· - 64#64) shared.stack).trans b.ready.root_entry_stack.symm)
  have sameInput := a.ready.root_entry_rdi.trans b.ready.root_entry_rdi.symm
  have sameDest := a.ready.root_entry_rsi.trans (shared.roots.trans b.ready.root_entry_rsi.symm)
  obtain ⟨serialA, serialB, rootTrace, pathA, pathB, resultA, resultB⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.domain_paired_replay a.ready.native_roots.borrowed b.ready.native_roots.borrowed sameStack sameInput sameDest
  obtain ⟨midA, rootA⟩ := a.ready.schedule_roots leftEnv firstA.length memoryA enterA.cells resultA pathA
  obtain ⟨midB, rootB⟩ := b.ready.schedule_roots rightEnv firstA.length memoryB enterB.cells resultB pathB
  exact ⟨_,_,_,_,start_checked enterA rootA le_rfl,start_checked enterB rootB le_rfl⟩

end Crypto.Kzg.ExtendedCells.X86_64
