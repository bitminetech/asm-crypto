import Proofs.KzgRootsOfUnity.X86Finish
import Proofs.KzgRootsOfUnity.X86Platform

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg platformState)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrInverse.X86_64 (block_agrees same_cell_of_read)
open EthLib.Base.ByteOrder (toLE)

abbrev Environment {base : Val} {s : Cpu} {order : Nat} (_ : Invocation base s order) :=
  Crypto.X86_64.Environment (scope base s order)

structure Result {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) (out : Cpu) : Prop where
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s
  value : ∀ i : Fin order, toLE 32 (readLimbs out.mem (element (s.regs.get .rdi) i.val).base).value =
    (reference order)[i.val]'(by rw [size_reference]; exact i.isLt)
  frame : ∀ p, (scope base s order).protected p → ¬(scope base s order).exclusive p → out.mem.read p = s.mem.read p

theorem Invocation.wrapper_held {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    ∀ (r : Wrapper) j, j < byteLength r.bytes → (scope base s order).protected (r.address base + BitVec.ofNat 64 j) := by
  intro r j h
  have listed : wrapperArea base r ∈ fixedRegions base s := by cases r <;> simp [fixedRegions]
  exact .inl ⟨_, listed, caller_region_contains_offset _ (c.fixedValid _ listed) j h⟩

theorem Invocation.multiply_held {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    ∀ j < byteLength Crypto.Kzg.FrMul.x86Instructions,
      (scope base s order).protected (multiplyBase base + BitVec.ofNat 64 j) := by
  intro j h
  have listed : Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base) ∈ fixedRegions base s := by simp [fixedRegions]
  exact .inl ⟨_, listed, caller_region_contains_offset _ (c.fixedValid _ listed) j h⟩

theorem schedule {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (facts : Returned c t) (env : Environment c) :
    ∃ (out : Cpu) (events : List Event), events.length ≤ stepBound order ∧ LinkedSchedule base c.authority env 0 s events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base s order) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, bound, path⟩ := facts.path
  obtain ⟨m, actual, held⟩ :=
    path.scheduled env c.permissions c.wrapper_held c.multiply_held 0 s.mem (KeepsBorrowed.refl _ _)
  have entry : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  have scheduleEntry : LinkedSchedule base c.authority env 0 s events {t with mem := m} :=
    Eq.mp (congrArg (fun x : Cpu => LinkedSchedule base c.authority env 0 x events {t with mem := m}) entry) actual
  refine ⟨_, events, bound, scheduleEntry, ⟨facts.pc, facts.stack, facts.live, facts.saved, path.keeps_platform, ?_, ?_⟩,
    path.borrowed_accesses c.permissions⟩
  · intro i
    have words : readLimbs m (element (s.regs.get .rdi) i.val).base =
        readLimbs t.mem (element (s.regs.get .rdi) i.val).base :=
      block_agrees _ (element_valid c.tableValid i.isLt) (by rfl)
        (fun p inside => same_cell_of_read (held p (.inr (.inr (element_contains c.tableValid i.isLt inside)))))
    change toLE 32 (readLimbs m (element (s.regs.get .rdi) i.val).base).value = _
    rw [words]
    exact prefix_reference facts.written i
  · intro p heldP nonexclusive
    exact (held p heldP).trans (path.keeps_unwritable p (fun writes => nonexclusive (c.permissions.write p writes)))

end Crypto.Kzg.RootsOfUnity.X86_64
