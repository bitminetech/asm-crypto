import Proofs.KzgExtendedCells.RISCVFirst
import Proofs.KzgExtendedCells.RISCVPadTrace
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
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess)
abbrev Trace := List (List Access)
def Allowed (base : Addr) (s : CPU) (es : Trace) :=
  ∀ e ∈ es, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a)

def paddingTrace (base : Addr) (src dst : Region) : Nat → Nat → Trace
  | _, 0 => []
  | i, n+1 => padTrace base src dst i ++ paddingTrace base src dst (i+1) n

theorem pad_length (base : Addr) (src dst : Region) (i n : Nat) :
    (paddingTrace base src dst i n).length = 8 * n := by
  induction n generalizing i with
  | zero => simp [paddingTrace]
  | succ n ih =>
    rw [paddingTrace,List.length_append,ih]
    have l : (padTrace base src dst i).length = 8 := rfl
    omega

variable {base : Addr} {s u : CPU} {i : Nat} (c : Invocation base s)
include c


def repeatPad : Nat → CPU → CPU
  | 0,u => u
  | n+1,u => repeatPad n (padOut u)

/-- Keep conversion from unfolding 16,384 machine transitions. The second
    projection exposes the exact iteration equation to the kernel. -/
private opaque padResult (s : CPU) : {v : CPU // v = repeatPad 16384 (saved s)} :=
  ⟨repeatPad 16384 (saved s),rfl⟩

def filled (s : CPU) := (padResult s).val

omit c in
theorem filled_eq (s : CPU) : filled s = repeatPad 16384 (saved s) := (padResult s).property

theorem pad_allowed (hi : i < 16384) :
    Allowed base s (padTrace base (coeff s) (poly s) i) := by
  intro e h a m
  simp only [padTrace,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  · rcases m with rfl | rfl
    · exact c.wrapper_fetch 42 2 (by decide +kernel)
    refine ⟨?_,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
    rintro _ ⟨k,hk,rfl⟩
    exact .inl (c.coeff_in _ (limb_byte c.coeff_valid (i := i) (by change 8 * i + 8 ≤ 131072;omega) ⟨k,hk⟩))
  · rcases m with rfl | rfl
    · exact c.wrapper_fetch 44 2 (by decide +kernel)
    refine ⟨fun _ h => h.elim,?_,fun _ h => h.elim,fun _ h => h.elim⟩
    rintro _ ⟨k,hk,rfl⟩
    exact .inr (.inr (.inl (limb_byte c.polyValid (i := i) (by change 8 * i + 8 ≤ 262144;omega) ⟨k,hk⟩)))
  · rcases m with rfl | rfl
    · exact c.wrapper_fetch 46 4 (by decide +kernel)
    refine ⟨fun _ h => h.elim,?_,fun _ h => h.elim,fun _ h => h.elim⟩
    rintro _ ⟨k,hk,rfl⟩
    exact .inr (.inr (.inl (limb_byte c.polyValid (i := (16384 + i)) (by change 8 * (16384 + i) + 8 ≤ 262144;omega) ⟨k,hk⟩)))
  · subst a; exact c.wrapper_fetch 50 2 (by decide +kernel)
  · subst a; exact c.wrapper_fetch 52 2 (by decide +kernel)
  · subst a; exact c.wrapper_fetch 54 2 (by decide +kernel)
  · subst a; exact c.wrapper_fetch 56 2 (by decide +kernel)
  · subst a; exact c.wrapper_fetch 58 2 (by decide +kernel)

theorem pad_all (n : Nat) (p : Pad base s u i) (finish : i+n = 16384) :
    Pad base s (repeatPad n u) 16384 ∧ Replay (images base) u (paddingTrace base (coeff s) (poly s) i n) (repeatPad n u) ∧ Allowed base s (paddingTrace base (coeff s) (poly s) i n) := by
  induction n generalizing i u with
  | zero =>
    have eq : i = 16384 := by omega
    subst i
    rw [paddingTrace,repeatPad]
    exact ⟨p,.nil u,fun _ h => by cases h⟩
  | succ n ih =>
    have hi : i < 16384 := by omega
    obtain ⟨done,tail,allowed⟩ := ih (p.next c hi) (by omega)
    rw [paddingTrace,repeatPad]
    refine ⟨done,(p.path c hi).append tail,?_⟩
    intro e h
    exact (List.mem_append.mp h).elim (pad_allowed c hi e) (allowed e)

open Crypto.HMACSHA256.RISCV64 (prologueEvents)

omit c in
def enterTrace (base sp : Addr) : Trace :=
    prologueEvents .key base sp ++
      [[.fetch (base + 28#64) 2], [.fetch (base + 30#64) 2], [.fetch (base + 32#64) 2],
       [.fetch (base + 34#64) 4], [.fetch (base + 38#64) 2], [.fetch (base + 40#64) 2]]

def frontTrace (base : Addr) (s : CPU) :=
  enterTrace base (s.reg 2#5) ++ paddingTrace base (coeff s) (poly s) 0 16384

theorem Invocation.front :
    Pad base s (filled s) 16384 ∧ Replay (images base) s (frontTrace base s) (filled s) ∧ Allowed base s (frontTrace base s) := by
  rw [filled_eq]
  obtain ⟨p,path,allow⟩ := pad_all c 16384 c.start rfl
  have first := c.first
  have access := c.first_access
  rw [first_trace,c.pc] at first access
  refine ⟨p,first.append path,?_⟩
  intro e h
  exact (List.mem_append.mp h).elim (access e) (allow e)


theorem Invocation.pad : Pad base s (filled s) 16384 := c.front.1

def rootEntry (base : Addr) (s : CPU) := rootsEntry base (filled s)
def rootTrace (base : Addr) (s : CPU) :=
  frontTrace base s ++ rootsTrace base

theorem Invocation.to_roots : Replay (images base) s (rootTrace base s) (rootEntry base s) ∧
    Allowed base s (rootTrace base s) := by
  have pc : (filled s).pc = base + 60#64 := c.pad.pc
  obtain ⟨path,access⟩ := roots_path c pc c.pad.fixed
  refine ⟨c.front.2.1.append path,?_⟩
  intro e h
  exact (List.mem_append.mp h).elim (c.front.2.2 e) (access e)

end Crypto.Kzg.ExtendedCells.RISCV64
