import Proofs.KzgExtendedCells.ARMFirst
import Proofs.KzgExtendedCells.ARMPadTrace
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Arm64 (State Reg)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canWrite)
open Crypto.ARM64.Imported (CPUProjection)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (CallAccess)
abbrev Trace := List InstructionObservation
abbrev Allowed (base : Word) (s : State) (events : Trace) :=
  ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e)

def paddingTrace (base sp : Word) (src dst : Region) : Nat → Nat → Trace
  | _, 0 => []
  | i, n+1 => padTrace base sp src dst i ++ paddingTrace base sp src dst (i+1) n

theorem pad_length (base sp : Word) (src dst : Region) (i n : Nat) :
    (paddingTrace base sp src dst i n).length = 8 * n := by
  induction n generalizing i with
  | zero => simp [paddingTrace]
  | succ n ih =>
    rw [paddingTrace,List.length_append,ih]
    have l : (padTrace base sp src dst i).length = 8 := rfl
    omega

variable {base : Word} {s u : State} {i : Nat} (c : Invocation base s)
include c

private theorem fetch (off : Nat) (fit : off + 4 ≤ 192) (p : Word)
    (hit : ∃ j, j < 4 ∧ p = base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :
    (scope base s).protected p := by
  obtain ⟨j,hj,rfl⟩ := hit
  have l : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact .inl ⟨_,l,caller_region_contains_offset _ (c.fixedValid _ l) _ (by change off+j < 192;omega)⟩


def repeatPad : Nat → State → State
  | 0,u => u
  | n+1,u => repeatPad n (padOut u)

/-- Keep conversion from unfolding 16,384 machine transitions. The second
    projection exposes the exact iteration equation to the kernel. -/
private opaque padResult (s : State) : {v : State // v = repeatPad 16384 (saved s)} :=
  ⟨repeatPad 16384 (saved s),rfl⟩

def filled (s : State) := (padResult s).val

omit c in
theorem filled_eq (s : State) : filled s = repeatPad 16384 (saved s) := (padResult s).property

theorem pad_keeps (n : Nat) (p : Pad base s u i) (finish : i+n = 16384)
    (r : Word) (h : ¬(poly s).Contains r) :
    (repeatPad n u).mem.cells r = u.mem.cells r := by
  induction n generalizing i u with
  | zero => rfl
  | succ n ih =>
    have hi : i < 16384 := by omega
    rw [repeatPad,ih (p.next c hi) (by omega)]
    exact p.outside c hi r h

theorem Invocation.filled_away (p : Word) (off : ¬(poly s).Contains p) :
    (filled s).mem.cells p = (frameMem s 96).cells p := by
  rw [filled_eq]
  exact pad_keeps c 16384 c.start rfl p off

theorem pad_allowed (hi : i < 16384) :
    Allowed base s (padTrace base (localStack s) (coeff s) (poly s) i) := by
  intro e h
  simp only [padTrace,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_,by simp [observedAccessEvent],fun _ h => h.elim,fun _ h => h.elim⟩
    rintro r (f | ⟨a,m,_,j,hj,rfl⟩)
    · exact fetch c 48 (by decide) r f
    obtain rfl := List.mem_singleton.mp m
    exact .inl (c.coeff_in _ (limb_byte c.coeff_valid (i := i) (by change 8 * i + 8 ≤ 131072;omega) ⟨j,hj⟩))
  · refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
    · rintro r (f | ⟨a,m,b,_⟩)
      · exact fetch c 52 (by decide) r f
      obtain rfl := List.mem_singleton.mp m
      contradiction
    · rintro r ⟨a,m,_,j,hj,rfl⟩
      obtain rfl := List.mem_singleton.mp m
      exact .inr (.inr (.inl (limb_byte c.polyValid (i := i) (by change 8 * i + 8 ≤ 262144;omega) ⟨j,hj⟩)))
  · refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
    · rintro r (f | ⟨a,m,b,_⟩)
      · exact fetch c 56 (by decide) r f
      obtain rfl := List.mem_singleton.mp m
      contradiction
    · rintro r ⟨a,m,_,j,hj,rfl⟩
      obtain rfl := List.mem_singleton.mp m
      exact .inr (.inr (.inl (limb_byte c.polyValid (i := (16384 + i)) (by change 8 * (16384 + i) + 8 ≤ 262144;omega) ⟨j,hj⟩)))
  · refine ⟨?_,by simp [observedAccessEvent,straightObs],fun _ h => h.elim,fun _ h => h.elim⟩
    rintro r (f | ⟨a,m,_⟩)
    · exact fetch c 60 (by decide) r f
    contradiction
  · refine ⟨?_,by simp [observedAccessEvent,straightObs],fun _ h => h.elim,fun _ h => h.elim⟩
    rintro r (f | ⟨a,m,_⟩)
    · exact fetch c 64 (by decide) r f
    contradiction
  · refine ⟨?_,by simp [observedAccessEvent,straightObs],fun _ h => h.elim,fun _ h => h.elim⟩
    rintro r (f | ⟨a,m,_⟩)
    · exact fetch c 68 (by decide) r f
    contradiction
  · refine ⟨?_,by simp [observedAccessEvent,straightObs],fun _ h => h.elim,fun _ h => h.elim⟩
    rintro r (f | ⟨a,m,_⟩)
    · exact fetch c 72 (by decide) r f
    contradiction
  · refine ⟨?_,by simp [observedAccessEvent],fun _ h => h.elim,fun _ h => h.elim⟩
    rintro r (f | ⟨a,m,_⟩)
    · exact fetch c 76 (by decide) r f
    contradiction

theorem pad_all (n : Nat) (p : Pad base s u i) (finish : i+n = 16384) :
    Pad base s (repeatPad n u) 16384 ∧ LinkedExecution (imageAt base) u (paddingTrace base (localStack s) (coeff s) (poly s) i n) (repeatPad n u) ∧ Allowed base s (paddingTrace base (localStack s) (coeff s) (poly s) i n) := by
  induction n generalizing i u with
  | zero =>
    have eq : i = 16384 := by omega
    subst i
    rw [paddingTrace,repeatPad]
    exact ⟨p,.nil u p.live,fun _ h => by cases h⟩
  | succ n ih =>
    have hi : i < 16384 := by omega
    obtain ⟨done,tail,allowed⟩ := ih (p.next c hi) (by omega)
    rw [paddingTrace,repeatPad]
    refine ⟨done,(p.path c hi).append tail,?_⟩
    intro e h
    exact (List.mem_append.mp h).elim (pad_allowed c hi e) (allowed e)

def frontTrace (base : Word) (s : State) :=
  enterTrace base (s.sp) ++ paddingTrace base (localStack s) (coeff s) (poly s) 0 16384

theorem Invocation.front :
    Pad base s (filled s) 16384 ∧ LinkedExecution (imageAt base) s (frontTrace base s) (filled s) ∧ Allowed base s (frontTrace base s) := by
  rw [filled_eq]
  obtain ⟨p,path,allow⟩ := pad_all c 16384 c.start rfl
  refine ⟨p,(enter_path c.pc (c.code .wrapper) c.live c.saves).append path,?_⟩
  intro e h
  exact (List.mem_append.mp h).elim (c.wrapper_owned e) (allow e)


theorem Invocation.pad : Pad base s (filled s) 16384 := c.front.1

def rootEntry (base : Word) (s : State) := powerEntry base (filled s)
def rootTrace (base : Word) (s : State) :=
  frontTrace base s ++ rootsTrace base (localStack s)

theorem Invocation.to_roots : LinkedExecution (imageAt base) s (rootTrace base s) (rootEntry base s) ∧
    Allowed base s (rootTrace base s) := by
  have pc : (filled s).pc = base + 80#64 := c.pad.pc
  have path := roots_path pc (c.front.2.1.keeps_code (c.code .wrapper)) c.pad.live
  rw [c.pad.stack] at path
  refine ⟨c.front.2.1.append path,?_⟩
  intro e h
  exact (List.mem_append.mp h).elim (c.front.2.2 e) (roots_owned c _ e)

end Crypto.Kzg.ExtendedCells.ARM64
