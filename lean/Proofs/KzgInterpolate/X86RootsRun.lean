import Proofs.KzgInterpolate.X86RootsInvoke

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg byteView)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (restrict restrict_scoped Returned)
open Crypto.Kzg.FrPow.X86_64 (block_agrees same_cell_of_read)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.Kzg.RootsOfUnity (element element_valid element_contains prefix_reference size_reference)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def Environment {profile : Profile} {base : Val} {s : Cpu} (_ : Invocation profile base s) := Crypto.X86_64.Environment (scope profile base s)

theorem Invocation.wrapper_held {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s)
    (site : Unit) (j : Nat) (inside : j < Crypto.Keccak256.byteLength ((family profile base).bytes site)) :
    (scope profile base s).protected ((family profile base).address site + BitVec.ofNat 64 j) := by
  cases site
  have valid := c.fixedValid (codeRegion profile base) (List.mem_cons_of_mem _ List.mem_cons_self)
  exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
    Crypto.ARM64.Imported.caller_region_contains_offset _ valid j inside⟩

theorem Invocation.root_scoped {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    ScopedAuthority (scope profile base s) c.native_roots.borrowed.authority := by
  have child := c.native_roots.borrowed.permissions
  exact ⟨fun p h => c.root_protected p (child.read p h), fun p h => c.root_exclusive p (child.write p h),
    fun p h => c.root_protected p (child.exec p h)⟩

structure FirstCall {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c)
    (trace : List Event) (m : Mem) : Prop where
  ran : Crypto.X86_64.Linked.LinkedSchedule (family profile base) c.authority env 0 s trace {rootEntry profile base s with mem := m}
  cells : KeepsBorrowed (scope profile base s) (rootEntry profile base s).mem.read m.read
  access : ∀ e ∈ trace, CallAccess (scope profile base s) (ReportedAccess e.1 e.2.1 e.2.2)
  tracePublic : trace = enterTrace profile base (s.regs.get .rsp)

theorem Invocation.first_call {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c) :
    ∃ trace m, FirstCall c env trace m := by
  have serial := c.first
  obtain ⟨m, ran, cells⟩ := serial.scheduled env c.permissions c.wrapper_held 0 s.mem (KeepsBorrowed.refl _ _)
  have init : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  have actual : Crypto.X86_64.Linked.LinkedSchedule (family profile base) c.authority env 0 s
      (observations (prepareRoots profile ++ [rootsCall profile]) s) {rootEntry profile base s with mem := m} :=
    Eq.mp (congrArg (fun initial : Cpu => Crypto.X86_64.Linked.LinkedSchedule (family profile base) c.authority env 0 initial
      (observations (prepareRoots profile ++ [rootsCall profile]) s) {rootEntry profile base s with mem := m}) init) ran
  exact ⟨_, m, actual, cells, serial.borrowed_accesses c.permissions, (enter_trace profile base s c.pc c.live).trans
    (congrArg (fun pc => enterTrace profile pc (s.regs.get .rsp)) c.pc)⟩

structure RootsRun {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c)
    (tick : Nat) (m : Mem) (trace : List Event) (out : Cpu) : Prop where
  ran : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedSchedule (rootsBase profile base) c.native_roots.borrowed.authority env tick
    {rootEntry profile base s with mem := m} trace out
  result : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Result c.native_roots out
  access : ∀ e ∈ trace, CallAccess (rootScope profile base s) (ReportedAccess e.1 e.2.1 e.2.2)
  kept : ∀ p, (scope profile base s).protected p → ¬(rootScope profile base s).exclusive p → out.mem.read p = m.read p

theorem Invocation.schedule_roots {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c)
    (tick : Nat) (m : Mem) (agree : KeepsBorrowed (scope profile base s) (rootEntry profile base s).mem.read m.read)
    {serial : Cpu} {trace : List Event}
    (result : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Returned c.native_roots.borrowed serial)
    (path : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedReplay (rootsBase profile base) c.native_roots.borrowed.authority (rootEntry profile base s) trace serial) :
    ∃ out, RootsRun c env tick m trace out := by
  obtain ⟨memory, ran, held⟩ := path.scheduled env c.root_scoped
    (fun r i inside => c.root_protected _ (.inl (c.native_roots.wrapper_shared r i inside)))
    (fun i inside => c.root_protected _ (.inl (c.native_roots.multiply_shared i inside))) tick m agree
  have untouched (p : Val) (owned : (scope profile base s).protected p) (outside : ¬(rootScope profile base s).exclusive p) :
      memory.read p = m.read p :=
    (held p owned).trans ((path.keeps_unwritable p (fun write => outside (c.native_roots.borrowed.permissions.write p write))).trans
      (agree p owned).symm)
  refine ⟨_, ran, ⟨result.pc, result.stack, result.live, result.status, result.saved, path.keeps_platform, ?_, ?_⟩,
    path.borrowed_accesses c.native_roots.borrowed.permissions, untouched⟩
  · intro i fit
    have words := block_read_same (element ((rootEntry profile base s).regs.get .rsi) i)
      (element_valid c.native_roots.tableValid fit) (by rfl)
      (m := byteView memory) (n := byteView serial.mem) (fun p inside =>
        same_cell_of_read (held p (c.root_protected p (.inr (.inr
          (element_contains c.native_roots.tableValid fit inside))))))
    rw [words]
    exact result.written i fit
  · intro p inScope outside
    exact (held p (c.root_protected p inScope)).trans
      (path.keeps_unwritable p (fun write => outside (c.native_roots.borrowed.permissions.write p write)))

theorem Invocation.run_roots {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c)
    (tick : Nat) (m : Mem) (agree : KeepsBorrowed (scope profile base s) (rootEntry profile base s).mem.read m.read) :
    ∃ out trace, RootsRun c env tick m trace out ∧ trace.length ≤ Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stepBound 64 := by
  obtain ⟨serial, result⟩ := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.serial c.native_roots.borrowed
  obtain ⟨trace, bound, path⟩ := result.path
  obtain ⟨out, ran⟩ := c.schedule_roots env tick m agree result path
  exact ⟨out, trace, ran, bound⟩

end Crypto.Kzg.Interpolate.X86_64
