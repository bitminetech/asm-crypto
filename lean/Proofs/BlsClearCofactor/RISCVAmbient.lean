import Proofs.BlsClearCofactor.RISCVScheduleFrame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}


open Crypto.RISCV64 (BorrowAgreement)
open Crypto.Baseline (EnvironmentAccess AccessEvent)

structure Included (sub sup : BorrowScope) : Prop where
  protectedAt : ∀ p, sub.protected p → sup.protected p
  exclusiveAt : ∀ p, sub.exclusive p → sup.exclusive p

structure Ambient (outer : BorrowScope) where
  schedule : MemorySchedule outer.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ i a, EnvironmentAccess outer (event i a)
  ram : ∀ p, outer.protected p → RAMWindow p 1

variable {outer : BorrowScope}

theorem Included.permissions (h : Included scope outer) (perm : Permits scope e) :
    Permits outer e := by
  intro row hr a ha
  have r := perm row hr a ha
  exact ⟨fun p x => h.protectedAt p (r.1 p x),fun p x => h.exclusiveAt p (r.2.1 p x),r.2.2⟩

def Ambient.restrict (ctx : Ambient outer) (h : Included scope outer) : MemorySchedule scope.protected :=
  ⟨ctx.schedule.advance,fun i a p here => ctx.schedule.preserves i a p (h.protectedAt p here)⟩

theorem Ambient.restricted_event (ctx : Ambient outer) (h : Included scope outer) (i : Nat) (s : CPU) :
    EnvironmentAccess scope (ctx.event i s) := by
  have perm := ctx.permitted i s
  exact ⟨fun p a => perm.1 p (h.exclusiveAt p a),fun p a => perm.2.1 p (h.protectedAt p a),
    fun p a => perm.2.2.1 p (h.protectedAt p a),fun p a => perm.2.2.2 p (h.protectedAt p a)⟩

theorem Included.restrict (h : Included scope outer) (agree : BorrowAgreement outer.protected s t) :
    BorrowAgreement scope.protected s t :=
  ⟨agree.pc,agree.registers,fun p a => agree.memory p (h.protectedAt p a)⟩

theorem Ambient.fixed (ctx : Ambient outer) (h : Included scope outer) (hold : outer.protected p) :
    Fixed (ctx.restrict h) p := fun i x => (ctx.schedule.preserves i x p hold).symm

theorem extend {a b : CPU} (before : BorrowAgreement outer.protected s t)
    (after : BorrowAgreement scope.protected a b)
    (serial : ∀ p, ¬scope.exclusive p → a.mem.cells p = s.mem.cells p)
    (preserved : ∀ p, outer.protected p → ¬scope.exclusive p → b.mem.cells p = t.mem.cells p) :
    BorrowAgreement outer.protected a b := by
  refine ⟨after.pc,after.registers,?_⟩
  intro addr held
  by_cases owned : scope.exclusive addr
  · exact after.memory addr (.inr owned)
  · rw [serial addr owned,preserved addr held owned,before.memory addr held]

theorem resume_entry (agree : BorrowAgreement outer.protected s t) (state : StateAgrees m t) :
    StateAgrees (resumeRAM m s.mem) s := by
  have rewrite : t.write s.mem = s := by
    cases s; cases t
    have pc := agree.pc
    have regs := agree.registers
    simp only at pc regs
    cases pc;cases regs;rfl
  simpa only [rewrite] using resumeRAM_registers m t s.mem state.regs

#print axioms resume_entry
end Crypto.BlsClearCofactor.RISCV64
