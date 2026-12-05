import Proofs.KzgDomain.X86RootsInvoke

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.RootsOfUnity.X86_64 (restrict restrict_scoped Returned)
open Crypto.Kzg.FrInverse.X86_64 (block_agrees same_cell_of_read)
open Crypto.Kzg.RootsOfUnity (element element_valid element_contains prefix_reference size_reference)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def Environment {base : Val} {s : Cpu} (_ : Invocation base s) := Crypto.X86_64.Environment (scope base s)

theorem Invocation.wrapper_held {base : Val} {s : Cpu} (c : Invocation base s)
    (site : Unit) (j : Nat) (inside : j < Crypto.Keccak256.byteLength ((family base).bytes site)) :
    (scope base s).protected ((family base).address site + BitVec.ofNat 64 j) := by
  cases site
  have valid := c.fixedValid (codeRegion base) (List.mem_cons_of_mem _ List.mem_cons_self)
  exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
    Crypto.ARM64.Imported.caller_region_contains_offset _ valid j inside⟩

theorem Invocation.root_scoped {base : Val} {s : Cpu} (c : Invocation base s) :
    ScopedAuthority (scope base s) c.native_roots.authority := by
  have child := c.native_roots.permissions
  exact ⟨fun p h => c.root_protected p (child.read p h), fun p h => c.root_exclusive p (child.write p h),
    fun p h => c.root_protected p (child.exec p h)⟩

structure FirstCall {base : Val} {s : Cpu} (c : Invocation base s) (env : Environment c)
    (trace : List Event) (m : Mem) : Prop where
  ran : Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 s trace {rootEntry s with mem := m}
  cells : KeepsBorrowed (scope base s) (rootEntry s).mem.read m.read
  access : ∀ e ∈ trace, CallAccess (scope base s) (ReportedAccess e.1 e.2.1 e.2.2)
  tracePublic : trace = enterTrace base (s.regs.get .rsp)

theorem Invocation.first_call {base : Val} {s : Cpu} (c : Invocation base s) (env : Environment c) :
    ∃ trace m, FirstCall c env trace m := by
  have serial := c.first
  obtain ⟨m, ran, cells⟩ := serial.scheduled env c.permissions c.wrapper_held 0 s.mem (KeepsBorrowed.refl _ _)
  have init : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  have actual : Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 s
      (observations (prepareRoots ++ [rootsCall]) s) {rootEntry s with mem := m} :=
    Eq.mp (congrArg (fun initial : Cpu => Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 initial
      (observations (prepareRoots ++ [rootsCall]) s) {rootEntry s with mem := m}) init) ran
  exact ⟨_, m, actual, cells, serial.borrowed_accesses c.permissions, (enter_trace s c.live).trans
    (congrArg (fun pc => enterTrace pc (s.regs.get .rsp)) c.pc)⟩

structure RootsRun {base : Val} {s : Cpu} (c : Invocation base s) (env : Environment c)
    (tick : Nat) (m : Mem) (trace : List Event) (out : Cpu) : Prop where
  ran : Crypto.Kzg.RootsOfUnity.X86_64.LinkedSchedule (rootsBase base) c.native_roots.authority env tick
    {rootEntry s with mem := m} trace out
  result : Crypto.Kzg.RootsOfUnity.X86_64.Result c.native_roots out
  access : ∀ e ∈ trace, CallAccess (rootScope base s) (ReportedAccess e.1 e.2.1 e.2.2)
  kept : ∀ p, (scope base s).protected p → ¬(rootScope base s).exclusive p → out.mem.read p = m.read p

theorem Invocation.schedule_roots {base : Val} {s : Cpu} (c : Invocation base s) (env : Environment c)
    (tick : Nat) (m : Mem) (agree : KeepsBorrowed (scope base s) (rootEntry s).mem.read m.read)
    {serial : Cpu} {trace : List Event}
    (result : Crypto.Kzg.RootsOfUnity.X86_64.Returned c.native_roots serial)
    (path : Crypto.Kzg.RootsOfUnity.X86_64.LinkedReplay (rootsBase base) c.native_roots.authority (rootEntry s) trace serial) :
    ∃ out, RootsRun c env tick m trace out := by
  obtain ⟨memory, ran, held⟩ := path.scheduled env c.root_scoped
    (fun r i inside => c.root_protected _ (c.native_roots.wrapper_held r i inside))
    (fun i inside => c.root_protected _ (c.native_roots.multiply_held i inside)) tick m agree
  have untouched (p : Val) (owned : (scope base s).protected p) (outside : ¬(rootScope base s).exclusive p) :
      memory.read p = m.read p :=
    (held p owned).trans ((path.keeps_unwritable p (fun write => outside (c.native_roots.permissions.write p write))).trans
      (agree p owned).symm)
  refine ⟨_, ran, ⟨result.pc, result.stack, result.live, result.saved, path.keeps_platform, ?_, ?_⟩,
    path.borrowed_accesses c.native_roots.permissions, untouched⟩
  · intro i
    have words : readLimbs memory (element ((rootEntry s).regs.get .rdi) i.val).base =
        readLimbs serial.mem (element ((rootEntry s).regs.get .rdi) i.val).base :=
      block_agrees _ (element_valid c.native_roots.tableValid i.isLt) (by rfl)
        (fun p inside => same_cell_of_read (held p (c.root_protected p (.inr (.inr
          (element_contains c.native_roots.tableValid i.isLt inside))))))
    change toLE 32 (readLimbs memory (element ((rootEntry s).regs.get .rdi) i.val).base).value = _
    rw [words]
    exact prefix_reference result.written i
  · intro p inScope outside
    exact (held p (c.root_protected p inScope)).trans
      (path.keeps_unwritable p (fun write => outside (c.native_roots.permissions.write p write)))

theorem Invocation.run_roots {base : Val} {s : Cpu} (c : Invocation base s) (env : Environment c)
    (tick : Nat) (m : Mem) (agree : KeepsBorrowed (scope base s) (rootEntry s).mem.read m.read) :
    ∃ out trace, RootsRun c env tick m trace out ∧ trace.length ≤ Crypto.Kzg.RootsOfUnity.X86_64.stepBound 4096 := by
  obtain ⟨serial, result⟩ := Crypto.Kzg.RootsOfUnity.X86_64.serial c.native_roots
  obtain ⟨trace, bound, path⟩ := result.path
  obtain ⟨out, ran⟩ := c.schedule_roots env tick m agree result path
  exact ⟨out, trace, ran, bound⟩

end Crypto.Kzg.Domain.X86_64
