import Proofs.KzgExtendedCells.X86First
import Proofs.KzgExtendedCells.X86PadTrace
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
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
abbrev Trace := List Event

def paddingTrace (base : Val) (src dst : Region) : Nat → Nat → Trace
  | _, 0 => []
  | i, n+1 => padTrace base src dst i ++ paddingTrace base src dst (i+1) n

theorem pad_length (base : Val) (src dst : Region) (i n : Nat) :
    (paddingTrace base src dst i n).length = 5 * n := by
  induction n generalizing i with
  | zero => simp [paddingTrace]
  | succ n ih =>
    rw [paddingTrace,List.length_append,ih]
    have l : (padTrace base src dst i).length = 5 := rfl
    omega

variable {profile : Profile} {base : Val} {s u : Cpu} {i : Nat} (c : Invocation profile base s)
include c


def repeatPad : Nat → Cpu → Cpu
  | 0,u => u
  | n+1,u => repeatPad n (padOut u)

/-- Keep conversion from unfolding 16,384 machine transitions. The second
    projection exposes the exact iteration equation to the kernel. -/
private opaque padResult (s : Cpu) : {v : Cpu // v = repeatPad 16384 (saved s)} :=
  ⟨repeatPad 16384 (saved s),rfl⟩

def filled (s : Cpu) := (padResult s).val

omit c in
theorem filled_eq (s : Cpu) : filled s = repeatPad 16384 (saved s) := (padResult s).property

theorem pad_all (n : Nat) (p : Pad profile base s u i) (finish : i+n = 16384) :
    Pad profile base s (repeatPad n u) 16384 ∧ LinkedReplay (family profile base) c.authority u (paddingTrace base (coeff s) (poly s) i n) (repeatPad n u) := by
  induction n generalizing i u with
  | zero =>
    have eq : i = 16384 := by omega
    subst i
    rw [paddingTrace,repeatPad]
    exact ⟨p,.nil u⟩
  | succ n ih =>
    have hi : i < 16384 := by omega
    obtain ⟨done,tail⟩ := ih (p.next c hi) (by omega)
    rw [paddingTrace,repeatPad]
    exact ⟨done,(p.path c hi).append tail⟩

def frontTrace (base : Val) (s : Cpu) :=
  enterTrace base (s.regs.get .rsp) ++ paddingTrace base (coeff s) (poly s) 0 16384

theorem Invocation.front :
    Pad profile base s (filled s) 16384 ∧ LinkedReplay (family profile base) c.authority s (frontTrace base s) (filled s) := by
  rw [filled_eq]
  obtain ⟨p,path⟩ := pad_all c 16384 c.start rfl
  exact ⟨p,c.first.append path⟩


theorem Invocation.pad : Pad profile base s (filled s) 16384 := c.front.1

def rootEntry (base : Val) (s : Cpu) := rootsEntry base (filled s)
def rootTrace (base : Val) (s : Cpu) :=
  frontTrace base s ++ rootsTrace base (s.regs.get .rsp - 56#64)
theorem Invocation.roots_target :
    canonical (rootsBase base) = true := by
  simpa [Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Wrapper.address] using
    ((c.rootsExecute .roots).code 0 (by decide +kernel)).1


theorem Invocation.to_roots :
    LinkedReplay (family profile base) c.authority s (rootTrace base s) (rootEntry base s) := by
  have pc : (filled s).rip = base + 52#64 := c.pad.pc
  have step := roots_path c pc c.pad.live c.pad.stack c.roots_target c.pad.fixed
  rw [c.pad.stack] at step
  exact c.front.2.append step

end Crypto.Kzg.ExtendedCells.X86_64
