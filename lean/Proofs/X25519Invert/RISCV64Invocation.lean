import Proofs.X25519Invert.RISCV64SailLinked
import Proofs.X25519Invert.RISCV64Regions
import Proofs.BlsFp6Mul.RISCVMemoryView

namespace Crypto.X25519.Invert.RISCV64

open Crypto.Baseline
open Crypto.BlsFp6Mul.RISCV64 (restrictMem view restricted_read8 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Keccak256 (byteLength)

def exponentRegion (base : Addr) : Region := ⟨tableBase base, 32⟩

def callScope (base : Addr) (s : CPU) : BorrowScope where
  shared p :=
    codeBytes base p ∨ (exponentRegion base).Contains p ∨
      (inputRegion s).Contains p
  exclusive p := (resultRegion s).Contains p ∨ (fullStack s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  aligned : base.toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  regions : EntryRegions cpu
  code : LinkedCodeLoaded base cpu.mem
  placement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address base) cpu.mem
  table : TableLoaded base cpu.mem
  tableValid : (exponentRegion base).Valid
  separatesCode : ∀ p, (callScope base cpu).exclusive p →
    ¬(codeBytes base p ∨ (exponentRegion base).Contains p)
  invertSuffix : cpu.mem.read16 (base + 176#64) = returnFetchSuffix
  multiplySuffix : cpu.mem.read16 (Routine.multiply.address base + 660#64) =
    Crypto.X25519.Mul.Standard.RISCV64.returnFetchSuffix
  window : ∀ p, (callScope base cpu).protected p → RAMWindow p 1

theorem Invocation.code_rights {base : Addr} (call : Invocation base) : CodeRights base call.cpu := by
  constructor
  intro r
  refine ⟨?_, ?_⟩
  · change (base + BitVec.ofNat 64 r.offset).toNat % 2 = 0
    have even : base.toNat % 2 = 0 := by have := call.aligned; omega
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : (2 : Nat) ∣ 2^64), Nat.add_mod, even]
    cases r <;> decide +kernel
  · exact (allPerm_true_iff _ _ _ _).mpr (fun i hi =>
      (allPerm_true_iff _ _ _ _).mp (call.placement r).executable i (by omega))

theorem Invocation.holds_code {base : Addr} (call : Invocation base) {p : Addr}
    (inside : codeBytes base p) : (callScope base call.cpu).protected p := Or.inl (Or.inl inside)

private theorem restricted_read16 (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    (restrictMem scope m).read16 p = m.read16 p := by
  simp only [Arm64.Memory.read16, restricted_read8]

noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let scope := callScope base c.cpu
  let mem := restrictMem scope c.cpu.mem
  have grants : ScopedPermissions scope mem := restricted_scope _ _
  have place (r : Routine) : ChunkCodePlacement r.bytes (r.address base) mem := by
    refine ⟨(c.placement r).window, ?_, (c.placement r).packed⟩
    rw [show mem = restrictMem scope c.cpu.mem from rfl, restricted_exec (by
      intro i hi
      exact .inl (.inl ⟨r, i, hi, rfl⟩))]
    exact (c.placement r).executable
  have reads (p : Addr) (held : scope.protected p) : mem.canRead p 1 = c.cpu.mem.canRead p 1 :=
    restricted_read (by
      intro i hi
      have zero : i = 0 := by omega
      subst i
      simpa using held)
  have writes (p : Addr) (held : scope.exclusive p) : mem.canWrite p 1 = c.cpu.mem.canWrite p 1 :=
    restricted_write (by
      intro i hi
      have zero : i = 0 := by omega
      subst i
      simpa using held)
  have cannotWrite (p : Addr) (held : codeBytes base p ∨ (exponentRegion base).Contains p) :
      ((mem.perm p).w && !(mem.perm p).x) = false := by
    cases h : (mem.perm p).w && !(mem.perm p).x
    · rfl
    · exact (c.separatesCode p (grants.write p h) held).elim
  have regions : EntryRegions (view scope c.cpu) :=
    { c.regions with
      stackRead := fun p hp => (reads p (.inr (.inr hp))).trans (c.regions.stackRead p hp)
      stackWrite := fun p hp => (writes p (.inr hp)).trans (c.regions.stackWrite p hp)
      inputRead := fun p hp => (reads p (.inl (.inr (.inr hp)))).trans (c.regions.inputRead p hp)
      outputWrite := fun p hp => (writes p (.inl hp)).trans (c.regions.outputWrite p hp) }
  have code : LinkedCodeLoaded base mem := by
    refine ⟨?_, fun r i hi => cannotWrite _ (.inl ⟨r, i, by omega, rfl⟩)⟩
    intro r i hi
    change UInt8.ofBitVec (mem.read8 (r.address base + BitVec.ofNat 64 i)) = _
    rw [show mem = restrictMem scope c.cpu.mem from rfl, restricted_read8]
    exact c.code.bytes r i hi
  have table : TableLoaded base mem := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [show mem = restrictMem scope c.cpu.mem from rfl, restricted_read8]
      exact c.table.bytes j hj
    · intro j hj
      exact (reads _ (.inl (.inr (.inl (caller_region_contains_offset _ c.tableValid j hj))))).trans (c.table.grant j hj)
    · intro j hj
      exact cannotWrite _ (.inr (caller_region_contains_offset _ c.tableValid j hj))
  exact { c with
    cpu := view scope c.cpu
    code := code
    regions := regions
    placement := place
    table := table
    invertSuffix := (restricted_read16 _ _ _).trans c.invertSuffix
    multiplySuffix := (restricted_read16 _ _ _).trans c.multiplySuffix }

theorem Invocation.clippedRights {base : Addr} (c : Invocation base) :
    ScopedPermissions (callScope base c.cpu) c.clipped.cpu.mem := restricted_scope _ _

theorem Invocation.schedule_replay {base : Addr} (call : Invocation base)
    {serial : CPU} {trace : List (List Access)} (path : LinkedReplay base call.cpu trace serial)
    (env : MemorySchedule (callScope base call.cpu).protected)
    (accesses : ∀ e ∈ trace, ∀ a ∈ e, CallAccess (callScope base call.cpu) (memoryEvent a))
    {machine : Machine} (board : ScalarBoard machine) (view : StateAgrees machine call.cpu) :
    ∃ out final, SailRun env 0 machine call.cpu trace final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (callScope base call.cpu).protected serial out ∧
      ∀ e ∈ trace, ∀ a ∈ e, CallAccess (callScope base call.cpu) (memoryEvent a) := by
  obtain ⟨out, checked, agreement⟩ := path.scheduled env 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (accesses e he a ha))
    (fun r i hi => call.holds_code ⟨r, i, by omega, rfl⟩)
  obtain ⟨final, retires, agrees, system⟩ := scheduled_transfer_preserves_system checked call.code call.placement
    (fun _ => call.holds_code) call.window accesses board view
  exact ⟨out, final, retires, agrees, system, agreement, accesses⟩

end Crypto.X25519.Invert.RISCV64
