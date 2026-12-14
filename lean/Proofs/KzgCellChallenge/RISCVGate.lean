import Proofs.KzgCellChallenge.RISCVEntry
import Proofs.KzgCellChallenge.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.CellChallenge.RISCV64.Qualified

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent Instruction)
open Crypto.Poly1305.RISCV64 (Op execute Replay observations decodeChunk align_link)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Keccak256 (byteLength)

variable {base : Addr} {image : Image}

structure Entry.Environment (c : Entry base) (held : BorrowScope) where
  schedule : MemorySchedule held.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess held (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  permissions : ScopedPermissions held c.cpu.mem
  code : ∀ i < byteLength prefixBytes + 2, held.protected (base + BitVec.ofNat 64 i)
  ram : ∀ p, held.protected p → RAMWindow p 1

theorem Entry.replay (c : Entry base) {held : BorrowScope} (env : c.Environment held)
    {ops : List Op} {events : List (List Access)} {s : CPU}
    (path : Replay prefixBytes base c.cpu ops events s) :
    ∃ m t, ScalarRun env.schedule 0 env.machine c.cpu events m t ∧ StateAgrees m t ∧
      SystemRegistersAgree env.machine m ∧ BorrowAgreement held.protected s t ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess held (memoryEvent a) := by
  obtain ⟨m, t, run, state, sys, eq⟩ := Crypto.Kzg.Challenge.RISCV64.schedule_segment path _
    env.permissions env.schedule 0 (BorrowAgreement.refl _ _) c.code c.placement env.code env.ram
    (by decide +kernel) (fun machine i profile wi => guard_sail_decode machine profile i wi)
    env.board env.initial
  exact ⟨m, t, run, state, sys, eq, path.borrowed_accesses env.permissions⟩

def kept (r : Reg) := r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5

theorem kept_reg (s : CPU) (r : Reg) (keep : kept r) :
    (execute checkOps s).reg r = s.reg r := by
  rw [← List.take_append_drop 10 checkOps, Crypto.Poly1305.RISCV64.execute_append, count_effect]
  obtain ⟨f, g, h, i, j, k⟩ := keep
  simp (config := {decide := true}) [checkOps, execute, counted, scalar, liftInstruction,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, f, g, h, i, j, k,
    Ne.symm f, Ne.symm g, Ne.symm h, Ne.symm i, Ne.symm j, Ne.symm k]
  all_goals
    split <;> simp only [CPU.reg, CPU.advance, CPU.put, Vector.getElem_set, BitVec.toNat_inj,
      if_neg (Ne.symm f), if_neg (Ne.symm g), if_neg (Ne.symm h), if_neg (Ne.symm i),
      if_neg (Ne.symm j), if_neg (Ne.symm k), if_neg f, if_neg g, if_neg h, if_neg i,
      if_neg j, if_neg k, ite_self]

def shortScope (c : Entry base) : BorrowScope where
  shared p := ∃ r ∈ c.request.shared ++ [⟨base, 64⟩, ⟨c.cpu.reg 11#5, c.extent⟩,
      ⟨c.cpu.reg 12#5, 32⟩], r.Contains p
  exclusive _ := False

structure Short (base : Addr) extends Entry base where
  small : extent < toEntry.need

structure Short.Result (c : Short base) (out : CPU) : Prop where
  status : out.reg 10#5 = 1#64
  insufficient : c.extent < scratchBytes c.args.commitments.size c.args.entries.size
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  unchanged : ∀ p, (shortScope c.toEntry).protected p → out.mem.cells p = c.cpu.mem.cells p

def Entry.head (c : Entry base) := observations checkOps c.cpu
def Short.events (c : Short base) := c.head ++ observations shortOps (execute checkOps c.cpu)

def Short.Execution (c : Short base) (env : c.toEntry.Environment (shortScope c.toEntry))
    (events : List (List Access)) (out : CPU × Machine) : Prop :=
  ScalarRun env.schedule 0 env.machine c.cpu events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

theorem Short.run (c : Short base) (env : c.toEntry.Environment (shortScope c.toEntry)) :
    ∃ out, c.Execution env c.events out ∧ c.events.length = 17 ∧ c.Result out.1 ∧
      ∀ e ∈ c.events, ∀ a ∈ e, CallAccess (shortScope c.toEntry) (memoryEvent a) := by
  have small : (c.cpu.mem.read64 (c.cpu.reg 11#5)).toNat < (required c.cpu).toNat := by
    rw [c.headerValue, c.threshold]; exact c.small
  have path := reject_run c.pc c.code c.grants c.reads small
  obtain ⟨m,t,run,state,sys,eq,footprint⟩ := c.replay env path
  obtain ⟨_, status, mem, sp, pc⟩ := short_execution c.cpu small
  have reg (r : Reg) : t.reg r = (execute shortOps (execute checkOps c.cpu)).reg r := by
    unfold CPU.reg; rw [← eq.registers]
  have other (r : Reg) (safe : kept r) : t.reg r = c.cpu.reg r := by
    rw [reg, short_result, ← kept_reg c.cpu r safe]
    have h := safe.2.2.2.1
    simp only [CPU.reg, CPU.put, Vector.getElem_set, BitVec.toNat_inj, if_neg (Ne.symm h), if_neg h]
  refine ⟨(t,m), ⟨run,state,sys⟩, path.event_count.trans rfl,
    ⟨(reg _).trans status, c.small, eq.pc.symm.trans (pc.trans (align_link _ c.returnAligned)),
      (reg _).trans sp, ?_, ?_, ?_⟩, footprint⟩
  · have all : ∀ i : Fin 13, kept (frameSlot i.val).register := by
      unfold kept; decide +kernel
    exact fun i => other _ (all i)
  · intro r hr
    apply other
    rcases hr with rfl | rfl <;> unfold kept <;> decide
  · intro p hp
    rw [← eq.memory p hp, mem]

#print axioms Short.run
end Crypto.Kzg.CellChallenge.RISCV64.Qualified
