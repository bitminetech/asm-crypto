import Proofs.SHA512OneShot.RISCV64CoreScheduleAdmission
import Proofs.Ed25519PublicKey.RISCV64SHARoundsAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (execute aligned_add)
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (SHARoundsMemory SHARoundsEntryMemory seedSHARoundsEntry_fromMemory
  seedSHARounds_fromMemory shaReadFromBytes forwardEven schedule_exec)

structure WordReadSpan (s : CPU) (p : Addr) (words : Nat) : Prop where
  ram : RAMWindow p (8 * words)
  aligned : p.toNat % 8 = 0
  read : ∀ i < words, s.mem.canRead (p + wordOffset i) 8 = true

structure RoundStages (base : Addr) (s : CPU) where
  roundSetup : SegmentAccess roundEntryImage roundEntryCode (blockScheduled s) (blockRoundsStart s)
  rounds : SegmentAccess roundLoopImage (iterateGroups 10) (blockRoundsStart s) (blockRoundsDone s)
  ready : SHARoundsMemory base (blockRoundsStart s)
  permissions : ∀ p, (blockRoundsStart s).mem.perm p = s.mem.perm p
  readable : ∀ p n, s.mem.canRead p n = true → (blockRoundsStart s).mem.canRead p n = true
  context : (blockRoundsStart s).reg 10#5 = s.reg 10#5

private structure ScheduleTrace (scope : BorrowScope) (s out : CPU) where
  events : List (List Crypto.RISCV64.Access)
  trace : SeedBorrowedTrace scope.protected s events out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
noncomputable def rounds_fromMemory {base : Addr} {s : CPU} {scope : BorrowScope}
    (scheduled : ScheduleStages base s) (rights : ScopedPermissions scope s.mem)
    (hash : WordReadSpan s (s.reg 10#5) 8) (table : WordReadSpan s (base + 1544#64) 80) :
    RoundStages base s := by
  let begin := blockScheduleStart s
  let ready := blockScheduled s
  let rounds := blockRoundsStart s
  let frame := s.reg 2#5
  let context := s.reg 10#5
  have traced : Nonempty (ScheduleTrace scope begin ready) := by
    obtain ⟨events, replay⟩ := schedule_borrowed (scope := scope) begin scheduled.ready.count
      scheduled.schedule (rights.preserved scheduled.permissions)
    exact ⟨⟨events, replay⟩⟩
  let trace := (Classical.choice traced).trace
  have text := scheduled.ready.text.borrowed trace
  have progress := runSchedule_effect 64 begin (by decide) scheduled.ready.count
  have readyPC : ready.pc = base + 210#64 := by
    rw [show ready.pc = _ from progress.2.2.2, show begin.pc = _ from scheduled.ready.pc, BitVec.add_assoc]
    rfl
  have readyEven : ready.pc.toNat % 2 = 0 := by
    rw [show ready.pc = _ from progress.2.2.2, if_neg (by decide : (64 : Nat) ≠ 0)]
    exact forwardEven begin.pc 106 scheduled.ready.even (by decide)
  have keeps (r : Crypto.RISCV64.Reg) (keep : (scheduleIterations 64).all (preservesReg r) = true) :
      ready.reg r = begin.reg r := by
    have eq : execute (scheduleIterations 64) begin = ready := schedule_exec 64 begin
    rw [← eq]
    exact run_reg_kept r _ begin keep
  have stack : ready.reg 2#5 = frame := (keeps 2#5 (by decide +kernel)).trans scheduled.stack
  have ctx : ready.reg 10#5 = context := (keeps 10#5 (by decide +kernel)).trans scheduled.hash
  have ctxAlign : context.toNat % 8 = 0 := hash.aligned
  have ctxRAM : RAMWindow context 64 := hash.ram
  have ctxRead (i : Nat) (fit : i < 8) : s.mem.canRead (context + wordOffset i) 8 = true := hash.read i fit
  have entry : SHARoundsEntryMemory base ready := ⟨text, readyPC, readyEven, ctx.symm ▸ ctxRAM,
    ctx.symm ▸ ctxAlign, by intro i fit; rw [ctx]; exact Crypto.Ed25519.PublicKey.RISCV64.SeedBorrowedTrace.keepsRead trace _ 8 (scheduled.readable _ 8 (ctxRead i fit))⟩
  have setup := seedSHARoundsEntry_fromMemory entry
  have start := roundEntry_effect ready
  have mem : rounds.mem = ready.mem := start.2.1
  have startPC : rounds.pc = base + 250#64 := by
    rw [show rounds.pc = _ from start.2.2.1, readyPC, BitVec.add_assoc]
    rfl
  have tableBase : rounds.reg 24#5 = base + 1544#64 := by
    rw [show rounds.reg 24#5 = _ from start.2.2.2.1, readyPC, BitVec.add_assoc]
    rfl
  have msgBase : rounds.reg 25#5 = frame := start.2.2.2.2.1.trans stack
  have grants : SHARoundsMemory base rounds := by
    refine ⟨text.segment setup (by decide +kernel) rfl, startPC, ?_, start.2.2.2.2.2.1,
      tableBase.symm ▸ table.ram, msgBase.symm ▸ scheduled.ready.ram,
      tableBase.symm ▸ table.aligned, msgBase.symm ▸ scheduled.ready.aligned, ?_, ?_⟩
    · rw [show rounds.pc = _ from start.2.2.1]
      exact forwardEven ready.pc 40 readyEven (by decide)
    · intro i fit
      rw [mem, tableBase]
      exact Crypto.Ed25519.PublicKey.RISCV64.SeedBorrowedTrace.keepsRead trace _ 8 (scheduled.readable _ 8 (table.read i fit))
    · intro i fit
      rw [mem, msgBase]
      apply shaReadFromBytes
      intro j within
      apply Crypto.Ed25519.PublicKey.RISCV64.SeedBorrowedTrace.keepsRead trace
      rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact scheduled.ready.read _ (by omega)
  refine ⟨setup, seedSHARounds_fromMemory grants, grants, ?_, ?_, start.2.2.2.2.2.2.2.1.trans ctx⟩
  · intro p
    rw [mem]
    exact (trace.permissions p).trans (scheduled.permissions p)
  · intro p n allowed
    rw [mem]
    exact Crypto.Ed25519.PublicKey.RISCV64.SeedBorrowedTrace.keepsRead trace p n (scheduled.readable p n allowed)

end Crypto.SHA512OneShot.RISCV64
