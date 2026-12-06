import Proofs.SHA512OneShot.RISCV64CoreRoundsAdmission
import Proofs.Ed25519PublicKey.RISCV64SHAFeedAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey.RISCV64 (SHAFeedMemory seedSHAFeed_fromMemory groups_exec forwardEven)

private structure RoundTrace (scope : BorrowScope) (s out : CPU) where
  events : List (List Crypto.RISCV64.Access)
  trace : SeedBorrowedTrace scope.protected s events out

structure FeedStages (base : Addr) (s : CPU) where
  digest : SegmentAccess feedForwardImage (feedWords 8) (blockRoundsDone s) (blockCore s)
  ready : SHAFeedMemory base (blockRoundsDone s)
  permissions : ∀ p, (blockRoundsDone s).mem.perm p = s.mem.perm p
  readable : ∀ p n, s.mem.canRead p n = true → (blockRoundsDone s).mem.canRead p n = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
noncomputable def feed_fromMemory {base : Addr} {s : CPU} {scope : BorrowScope}
    (work : RoundStages base s) (rights : ScopedPermissions scope s.mem)
    (hash : WordReadSpan s (s.reg 10#5) 8)
    (write : ∀ i < 8, s.mem.canWrite (s.reg 10#5 + wordOffset i) 8 = true) : FeedStages base s := by
  let start := blockRoundsStart s
  let finish := blockRoundsDone s
  have traced : Nonempty (RoundTrace scope start finish) := by
    obtain ⟨events, replay⟩ := eighty_rounds_borrowed (scope := scope) start work.ready.count work.rounds
      (rights.preserved work.permissions)
    exact ⟨⟨events, replay⟩⟩
  let trace := (Classical.choice traced).trace
  have text := work.ready.text.borrowed trace
  have run := runGroups_effect 10 start (by decide) work.ready.count
  have pc : finish.pc = base + 1390#64 := by
    rw [show finish.pc = _ from run.2.2.2, show start.pc = _ from work.ready.pc, BitVec.add_assoc]
    rfl
  have even : finish.pc.toNat % 2 = 0 := by
    rw [show finish.pc = _ from run.2.2.2, if_neg (by decide : (10 : Nat) ≠ 0)]
    exact forwardEven start.pc 1142 work.ready.even (by decide)
  have ctx : finish.reg 10#5 = s.reg 10#5 := by
    have eq : execute (iterateGroups 10) start = finish := groups_exec 10 start
    rw [← eq]
    exact (run_reg_kept 10#5 _ start (by decide +kernel)).trans work.context
  have perm (p : Addr) : finish.mem.perm p = s.mem.perm p :=
    (trace.permissions p).trans (work.permissions p)
  have read (p : Addr) (n : Nat) (before : s.mem.canRead p n = true) : finish.mem.canRead p n = true :=
    Crypto.Ed25519.PublicKey.RISCV64.SeedBorrowedTrace.keepsRead trace p n (work.readable p n before)
  have grants : SHAFeedMemory base finish := by
    refine ⟨text, pc, even, ctx.symm ▸ hash.ram, ctx.symm ▸ hash.aligned, ?_, ?_⟩
    · intro j fit
      rw [ctx]
      exact read _ 8 (hash.read j fit)
    · intro j fit
      change finish.mem.allPerm (fun p => p.w && !p.x) _ 8 = true
      rw [allPerm_eq_of_perm perm, ctx]
      exact write j fit
  exact ⟨seedSHAFeed_fromMemory grants, grants, perm, read⟩

noncomputable def blockCore_fromMemory {base : Addr} {s : CPU} {scope : BorrowScope} {block : Block}
    (foot : BlockParserFootprint base s) (core : CoreInput s block) (rights : ScopedPermissions scope s.mem)
    (hash : WordReadSpan s (s.reg 10#5) 8) (table : WordReadSpan s (base + 1536#64) 80)
    (write : ∀ i < 8, s.mem.canWrite (s.reg 10#5 + wordOffset i) 8 = true) : BlockCorePlacement s :=
  let schedule := schedule_fromMemory foot rights core
  let rounds := rounds_fromMemory schedule rights hash table
  let feed := feed_fromMemory rounds rights hash write
  ⟨schedule.parse, schedule.setup, schedule.schedule, rounds.roundSetup, rounds.rounds, feed.digest⟩

end Crypto.SHA512OneShot.RISCV64
