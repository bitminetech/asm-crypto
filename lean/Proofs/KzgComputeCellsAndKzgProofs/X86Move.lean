import Proofs.KzgComputeCellsAndKzgProofs.X86First
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 40000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.Kzg.Fft (Request Canonical)
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
private theorem scheduled_platform {Image : Type} {code : Family Image} {authority : Authority}
    {borrow : BorrowScope} {env : Crypto.X86_64.Environment borrow} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule code authority env tick s events out) : platformState out = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (code.platform form _ live)

private theorem abi_of_platform {s t : Cpu} (h : platformState s = platformState t) :
    abiPlatform s = abiPlatform t :=
  congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) h


open Crypto.X86_64 (byteView MemoryEffect read64_write64 byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)


abbrev Trace := List Event
abbrev Environment {profile : Profile} {base : Val} {s : Cpu} {size : Nat} (_ : Invocation rom profile base s size) :=
  Crypto.X86_64.Environment (scope rom profile base s size)

theorem Invocation.wrapper_held {profile : Profile} {base : Val} {s : Cpu} {size : Nat} (c : Invocation rom profile base s size)
    (site : Unit) (j : Nat) (inside : j < Crypto.Keccak256.byteLength ((family profile base).bytes site)) :
    (scope rom profile base s size).protected ((family profile base).address site + BitVec.ofNat 64 j) := by
  cases site
  have valid := c.mapping.constantsValid (codeRegion profile base) (.inl rfl)
  exact .inl (.inr (.inr ⟨_,.inl rfl,Crypto.ARM64.Imported.caller_region_contains_offset _ valid j inside⟩))

variable {profile : Profile} {base : Val} {s u v out : Cpu} {size : Nat} {c : Invocation rom profile base s size}
    {env : Environment c} {tick : Nat} {obs : Trace}

def Allowed (rom : Crypto.Baseline.Region → Prop) (profile : Profile) (base : Val) (s : Cpu) (size : Nat) (es : Trace) :=
  ∀ e ∈ es, CallAccess (scope rom profile base s size) (ReportedAccess e.1 e.2.1 e.2.2)

structure Step {profile : Profile} {base : Val} {s : Cpu} {size : Nat} {c : Invocation rom profile base s size} (env : Environment c)
    (tick : Nat) (u : Cpu) (events : Trace) (out : Cpu) : Prop where
  path : LinkedSchedule (family profile base) c.authority env tick u events out
  access : Allowed rom profile base s size events

theorem Step.platform (run : Step (c := c) env tick u obs out) : abiPlatform out = abiPlatform u :=
  abi_of_platform (scheduled_platform run.path)

theorem move (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (serial : LinkedReplay (family profile base) c.authority u obs v) :
    ∃ m, Step (c := c) env tick u obs {v with mem := m} ∧ KeepsBorrowed (scope rom profile base s size) v.mem.read m.read := by
  obtain ⟨m,ran,cells⟩ := serial.scheduled env c.permissions c.wrapper_held tick u.mem (KeepsBorrowed.refl _ _)
  have init : ({u with mem := u.mem} : Cpu) = u := by cases u;rfl
  exact ⟨m,⟨Eq.mp (congrArg (fun init => LinkedSchedule (family profile base) c.authority env tick init obs
    {v with mem := m}) init) ran,serial.borrowed_accesses c.permissions⟩,cells⟩

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
