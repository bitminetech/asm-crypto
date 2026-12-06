import Proofs.Ed25519PublicKey.RISCV64SHARoundsAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure CallerSHARounds (root compressor : CPU) where
  schedule : CallerSHASchedule root compressor
  roundSetup : SegmentAccess roundEntryImage roundEntryCode (blockScheduled (blockInside compressor))
    (blockRoundsStart (blockInside compressor))
  rounds : SegmentAccess roundLoopImage (iterateGroups 10) (blockRoundsStart (blockInside compressor))
    (blockRoundsDone (blockInside compressor))
  ready : SHARoundsMemory compressor.pc (blockRoundsStart (blockInside compressor))
  permissions : ∀ p, (blockRoundsStart (blockInside compressor)).mem.perm p = root.mem.perm p
  readable : ∀ p n, root.mem.canRead p n = true → (blockRoundsStart (blockInside compressor)).mem.canRead p n = true
  context : (blockRoundsStart (blockInside compressor)).reg 10#5 = (root.reg 2#5 - 1664#64) + 864#64


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem publicKeySHA_roundMemory {s compressor : CPU} (caller : PublicKeyEntryMemory s)
    (scheduled : CallerSHASchedule s compressor) (codePC : compressor.pc = s.pc - 2240#64)
    (rights : ScopedPermissions (publicKeyScope s) s.mem) (pcAligned : s.pc.toNat % 8 = 0)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (table : RAMWindow (s.pc - 704#64) 640)
    (tableRead : ∀ i < 80, s.mem.canRead (s.pc - 704#64 + wordOffset i) 8 = true) :
    CallerSHARounds s compressor := by
  let begin := blockScheduleStart (blockInside compressor)
  let ready := blockScheduled (blockInside compressor)
  let rounds := blockRoundsStart (blockInside compressor)
  let frame := s.reg 2#5 - 1664#64
  let context := frame + 864#64
  obtain ⟨_, trace⟩ := schedule_borrowed (scope := publicKeyScope s) begin scheduled.ready.count scheduled.schedule
    (rights.preserved scheduled.permissions)
  have text := scheduled.ready.text.borrowed trace
  have progress := runSchedule_effect 64 begin (by decide) scheduled.ready.count
  have readyPC : ready.pc = compressor.pc + 208#64 := by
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
  have ctxAlign : context.toNat % 8 = 0 := aligned_add _ _ scheduled.ready.aligned (by decide)
  have ctxRAM : RAMWindow context 64 := caller.stackRAM.offset (k := 864) (size := 64) (by decide) (by decide)
  have ctxRead (i : Nat) (fit : i < 8) : s.mem.canRead (context + wordOffset i) 8 = true := by
    apply shaReadFromBytes
    intro j within
    change s.mem.canRead (frame + BitVec.ofNat 64 864 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) 1 = true
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact stackRead _ (by omega)
  have entry : SHARoundsEntryMemory compressor.pc ready := ⟨text, readyPC, readyEven, ctx.symm ▸ ctxRAM,
    ctx.symm ▸ ctxAlign, by intro i fit; rw [ctx]; exact SeedBorrowedTrace.keepsRead trace _ 8 (scheduled.readable _ 8 (ctxRead i fit))⟩
  have setup := seedSHARoundsEntry_fromMemory entry
  have start := roundEntry_effect ready
  have mem : rounds.mem = ready.mem := start.2.1
  have startPC : rounds.pc = compressor.pc + 248#64 := by
    rw [show rounds.pc = _ from start.2.2.1, readyPC, BitVec.add_assoc]
    rfl
  have tableBase : rounds.reg 24#5 = s.pc - 704#64 := by
    rw [show rounds.reg 24#5 = _ from start.2.2.2.1, readyPC, codePC]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have tableAligned : (s.pc - 704#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 704 + s.pc.toNat) % 8 = 0
    omega
  have msgBase : rounds.reg 25#5 = frame := start.2.2.2.2.1.trans stack
  have grants : SHARoundsMemory compressor.pc rounds := by
    refine ⟨text.segment setup (by decide +kernel) rfl, startPC, ?_, start.2.2.2.2.2.1,
      tableBase.symm ▸ table, msgBase.symm ▸ scheduled.ready.ram,
      tableBase.symm ▸ tableAligned, msgBase.symm ▸ scheduled.ready.aligned, ?_, ?_⟩
    · rw [show rounds.pc = _ from start.2.2.1]
      exact forwardEven ready.pc 40 readyEven (by decide)
    · intro i fit
      rw [mem, tableBase]
      exact SeedBorrowedTrace.keepsRead trace _ 8 (scheduled.readable _ 8 (tableRead i fit))
    · intro i fit
      rw [mem, msgBase]
      apply shaReadFromBytes
      intro j within
      apply SeedBorrowedTrace.keepsRead trace
      rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact scheduled.ready.read _ (by omega)
  refine ⟨scheduled, setup, seedSHARounds_fromMemory grants, grants, ?_, ?_, start.2.2.2.2.2.2.2.1.trans ctx⟩
  · intro p
    rw [mem]
    exact (trace.permissions p).trans (scheduled.permissions p)
  · intro p n allowed
    rw [mem]
    exact SeedBorrowedTrace.keepsRead trace p n (scheduled.readable p n allowed)

end Crypto.Ed25519.PublicKey.RISCV64
