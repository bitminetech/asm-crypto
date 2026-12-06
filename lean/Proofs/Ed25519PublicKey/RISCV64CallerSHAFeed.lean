import Proofs.Ed25519PublicKey.RISCV64SHAFeedAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure CallerSHAFeed (root compressor : CPU) where
  rounds : CallerSHARounds root compressor
  digest : SegmentAccess feedForwardImage (feedWords 8) (blockRoundsDone (blockInside compressor))
    (blockCore (blockInside compressor))
  ready : SHAFeedMemory compressor.pc (blockRoundsDone (blockInside compressor))
  permissions : ∀ p, (blockRoundsDone (blockInside compressor)).mem.perm p = root.mem.perm p
  readable : ∀ p n, root.mem.canRead p n = true → (blockRoundsDone (blockInside compressor)).mem.canRead p n = true


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem publicKeySHA_feedMemory {s compressor : CPU} (caller : PublicKeyEntryMemory s)
    (work : CallerSHARounds s compressor) (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true) :
    CallerSHAFeed s compressor := by
  let start := blockRoundsStart (blockInside compressor)
  let finish := blockRoundsDone (blockInside compressor)
  let frame := s.reg 2#5 - 1664#64
  let context := frame + 864#64
  obtain ⟨_, trace⟩ := eighty_rounds_borrowed (scope := publicKeyScope s) start work.ready.count work.rounds
    (rights.preserved work.permissions)
  have text := work.ready.text.borrowed trace
  have run := runGroups_effect 10 start (by decide) work.ready.count
  have pc : finish.pc = compressor.pc + 1390#64 := by
    rw [show finish.pc = _ from run.2.2.2, show start.pc = _ from work.ready.pc, BitVec.add_assoc]
    rfl
  have even : finish.pc.toNat % 2 = 0 := by
    rw [show finish.pc = _ from run.2.2.2, if_neg (by decide : (10 : Nat) ≠ 0)]
    exact forwardEven start.pc 1142 work.ready.even (by decide)
  have ctx : finish.reg 10#5 = context := by
    have eq : execute (iterateGroups 10) start = finish := groups_exec 10 start
    rw [← eq]
    exact (run_reg_kept 10#5 _ start (by decide +kernel)).trans work.context
  have ctxRAM : RAMWindow context 64 := caller.stackRAM.offset (k := 864) (size := 64) (by decide) (by decide)
  have ctxAlign : context.toNat % 8 = 0 := aligned_add _ _ work.schedule.ready.aligned (by decide)
  have perm (p : Addr) : finish.mem.perm p = s.mem.perm p :=
    (trace.permissions p).trans (work.permissions p)
  have grants : SHAFeedMemory compressor.pc finish := by
    refine ⟨text, pc, even, ctx.symm ▸ ctxRAM, ctx.symm ▸ ctxAlign, ?_, ?_⟩
    · intro j fit
      rw [ctx]
      apply shaReadFromBytes
      intro i small
      apply SeedBorrowedTrace.keepsRead trace
      apply work.readable
      change s.mem.canRead (frame + BitVec.ofNat 64 864 + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 i) 1 = true
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact stackRead _ (by omega)
    · intro j fit
      change finish.mem.allPerm (fun p => p.w && !p.x) _ 8 = true
      rw [allPerm_eq_of_perm perm, ctx]
      apply (allPerm_true_iff _ _ _ _).mpr
      intro k small
      change ((s.mem.perm (frame + BitVec.ofNat 64 864 + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k)).w &&
        !(s.mem.perm (frame + BitVec.ofNat 64 864 + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k)).x) = true
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact (allPerm_true_iff _ _ _ _).mp caller.stackWrite _ (by omega)
  exact ⟨work, seedSHAFeed_fromMemory grants, grants, perm, fun p n allowed =>
    SeedBorrowedTrace.keepsRead trace p n (work.readable p n allowed)⟩

end Crypto.Ed25519.PublicKey.RISCV64
