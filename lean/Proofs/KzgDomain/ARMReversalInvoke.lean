import Proofs.KzgDomain.ARMReversalRun

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn codeLoaded_of_cells
  caller_region_contains_offset observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution)
open Crypto.KzgBitReversal (arena)

def reversalEntry (base : Word) (s : State) : State :=
  ((readyReversal s).writeReg64 .lr (base + 0x38#64)).setPC (reversalBase base)

private theorem linked_args (t : State) (link pc : Word) :
    let out := (t.writeReg64 .lr link).setPC pc
    out.pc = pc ∧ out.sp = t.sp ∧ out.readReg64 .x0 = t.readReg64 .x0 ∧ out.readReg64 .x1 = t.readReg64 .x1 ∧
      out.readReg64 .x2 = t.readReg64 .x2 ∧ out.readReg64 .lr = link ∧ out.status = t.status ∧ out.mem = t.mem := by
  have eq (r : BitVec 5) (different : r ≠ 30#5) :=
    Crypto.Kzg.FrFromU64.ARM64.branch_reg t pc link r different
  refine ⟨rfl, rfl, eq 0#5 (by decide), eq 1#5 (by decide), eq 2#5 (by decide), ?_, rfl, rfl⟩
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]

theorem reversal_entry_args (base : Word) (s : State) :
    (reversalEntry base s).pc = reversalBase base ∧ (reversalEntry base s).sp = s.sp ∧
    (reversalEntry base s).readReg64 .x0 = s.readReg64 .x19 ∧ (reversalEntry base s).readReg64 .x1 = 4096#64 ∧
    (reversalEntry base s).readReg64 .x2 = 32#64 ∧ (reversalEntry base s).readReg64 .lr = base + 0x38#64 ∧
    (reversalEntry base s).status = s.status ∧ (reversalEntry base s).mem = s.mem := by
  have next := linked_args (readyReversal s) (base + 0x38#64) (reversalBase base)
  have args := ready_reversal_registers s
  exact ⟨next.1, next.2.1.trans args.1, next.2.2.1.trans args.2.1, next.2.2.2.1.trans args.2.2.1,
    next.2.2.2.2.1.trans args.2.2.2.1, next.2.2.2.2.2.1,
    next.2.2.2.2.2.2.1.trans args.2.2.2.2.1, next.2.2.2.2.2.2.2.trans args.2.2.2.2.2⟩

def reversalScope (base : Word) (s : State) :=
  Crypto.KzgBitReversal.ARM64.scope (reversalBase base) (table s)

/-- Facts passed across the linked Roots return, before preparing the second call. -/
structure BeforeReversal (base : Word) (original middle : State) : Prop where
  pc : middle.pc = base + 0x28#64
  live : middle.status = .Running
  stack : middle.sp = localStack original
  destination : middle.readReg64 .x19 = original.readReg64 .x0
  code : ∀ p, (Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base)).Contains p →
    middle.mem.cells p = original.mem.cells p
  outputRead : ∀ p, (table original).Contains p → middle.mem.canRead p 1 = true
  outputWrite : ∀ p, (table original).Contains p → middle.mem.canWrite p 1 = true

theorem Invocation.reversal_region {base : Word} {s : State} (_ : Invocation base s) :
    Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) ∈ fixedRegions base :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem Invocation.reversal_view_agrees {base : Word} {s middle : State} (c : Invocation base s)
    (ready : BeforeReversal base s middle) :
    SameCellsOn (reversalScope base s).protected (borrowedState (reversalScope base s) (reversalEntry base middle)).mem
      (reversalEntry base middle).mem := by
  have entry := reversal_entry_args base middle
  apply borrowed_cells
  intro p protect outside
  rcases protect with code | output
  · rw [entry.2.2.2.2.2.2.2]
    have permission : middle.mem.perm p = s.mem.perm p := by simp only [Memory.perm, ready.code p code]
    rw [permission]
    cases writ : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · rcases c.permissions.write p writ with stack | table
      · exact (c.stackFixed _ c.reversal_region p ⟨stack, code⟩).elim
      · exact (c.tableFixed _ c.reversal_region p ⟨table, code⟩).elim
  · exact (outside output).elim

noncomputable def Invocation.native_reversal {base : Word} {s middle : State} (c : Invocation base s)
    (ready : BeforeReversal base s middle) : Crypto.KzgBitReversal.ARM64.Invocation (reversalBase base) := by
  let viewed := borrowedState (reversalScope base s) (reversalEntry base middle)
  have entry := reversal_entry_args base middle
  have destination : viewed.readReg64 .x0 = s.readReg64 .x0 := entry.2.2.1.trans ready.destination
  have array : arena (viewed.readReg64 .x0) 12 32 = table s := by rw [destination]; rfl
  have region : (⟨(imageAt base .reversal).base, (imageAt base .reversal).code.length⟩ : Region) =
      Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) := rfl
  have same := c.reversal_view_agrees ready
  refine {
    cpu := viewed
    pc := entry.1
    live := entry.2.2.2.2.2.2.1.trans ready.live
    imageLoaded := ?_
    codeValid := c.fixedValid _ c.reversal_region
    stackAligned := ?_
    bits := 12
    bitsPositive := by decide
    bitsFit := by decide
    stride := 32
    multiple := by decide
    lengthArg := entry.2.2.2.1
    sizeArg := entry.2.2.2.2.1
    extent := array ▸ c.tableValid
    readable := ?_
    writable := ?_
    rights := ?_
  }
  · apply codeLoaded_of_cells c.reversalCode
    intro i inside
    have byte := caller_region_contains_offset _ (region.symm ▸ c.fixedValid _ c.reversal_region) i inside
    rw [region] at byte
    exact (same _ (.inl byte)).trans ((congrArg (fun m : Memory => m.cells _) entry.2.2.2.2.2.2.2).trans (ready.code _ byte))
  · change (reversalEntry base middle).sp.toNat % 16 = 0
    rw [entry.2.1, ready.stack]
    exact local_aligned c
  · intro p inside
    rw [array] at inside
    exact (read_byte_of_cell (same p (.inr inside))).trans
      ((congrArg (fun m : Memory => m.canRead p 1) entry.2.2.2.2.2.2.2).trans (ready.outputRead p inside))
  · intro p inside
    rw [array] at inside
    exact (write_byte_of_cell (same p (.inr inside))).trans
      ((congrArg (fun m : Memory => m.canWrite p 1) entry.2.2.2.2.2.2.2).trans (ready.outputWrite p inside))
  · rw [array]
    exact borrowed_permissions _ _

end Crypto.Kzg.Domain.ARM64
