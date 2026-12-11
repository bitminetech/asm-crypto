import Proofs.SHA512Update.RISCV64UpdateControl
import Proofs.SHA512Update.RISCV64Return
import Proofs.SHA512OneShot.RISCV64TailCopySail

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg Access Branch Instruction)
open Crypto.Poly1305.RISCV64 (Op execute publicPath PublicFlow)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (TailCopyPlacement runTailCopy_result tailCopy_sailTracePublic)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count borrowedSegment_observed observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

def refillCopyStart (s : CPU) := execute refillArgs (refillSelected s)
def refillCopyDone (s : CPU) (n : Nat) := seedCopyAfterGuard (runSeedCopy (refillCopyStart s) n)
def refillRouted (s : CPU) (n : Nat) := execute refillGate (refillCopyDone s n)

structure RefillPlan (base : Addr) (s : CPU) (n : Nat) where
  pc : s.pc = base + 60#64
  start : RefillPlacement s
  count : refillAmount s = BitVec.ofNat 64 n
  bound : n ≤ 127
  apart : ∀ i < n, n ≤ (s.reg 9#5 + BitVec.ofNat 64 i - (s.reg 8#5 + 72#64 + s.reg 19#5)).toNat
  copy : TailCopyPlacement (refillCopyStart s) n
  gate : SegmentAccess refillGateImage refillGate (refillCopyDone s n) (refillRouted s n)

structure RefillCopyResult (s t : CPU) (n : Nat) : Prop where
  source : t.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 n
  context : t.reg 8#5 = s.reg 8#5
  remaining : t.reg 18#5 = s.reg 18#5 - BitVec.ofNat 64 n
  filled : t.reg 19#5 = s.reg 19#5 + BitVec.ofNat 64 n
  stack : t.reg 2#5 = s.reg 2#5
  copied : ∀ i < n, t.mem.read8 (s.reg 8#5 + 72#64 + s.reg 19#5 + BitVec.ofNat 64 i) =
    s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 i)
  outside : ∀ p, n ≤ (p - (s.reg 8#5 + 72#64 + s.reg 19#5)).toNat → t.mem.cells p = s.mem.cells p

theorem refill_copy_effect {s : CPU} {base : Addr} {n : Nat} (g : RefillPlan base s n) :
    RefillCopyResult s (refillCopyDone s n) n ∧ (refillCopyDone s n).pc = base + 106#64 := by
  let start := refillCopyStart s
  let cp := runSeedCopy start n
  let out := refillCopyDone s n
  have e := refill_args_effect s
  have count : start.reg 6#5 = BitVec.ofNat 64 n := e.1.trans g.count
  have dst : start.reg 7#5 = s.reg 8#5 + 72#64 + s.reg 19#5 := e.2.1
  have src : start.reg 9#5 = s.reg 9#5 := e.2.2.2.2.1
  have mem : start.mem = s.mem := e.2.2.2.2.2.2.2.2
  have pc : start.pc = s.pc + 26#64 := e.2.2.2.2.2.2.2.1
  have apart : ∀ i < n, n ≤ (start.reg 9#5 + BitVec.ofNat 64 i - start.reg 7#5).toNat := by
    intro i hi
    rw [dst, src]
    exact g.apart i hi
  have body := runTailCopy_result start n (Nat.le_trans g.bound (by decide)) count apart n (Nat.le_refl _)
  have zero : cp.reg 6#5 = 0#64 := by
    rw [show cp.reg 6#5 = _ from body.count, Nat.sub_self]
  have done : out = cp.advance 20 := seedCopyGuard_out cp zero
  have same (r : Reg) (a : r ≠ 6#5) (b : r ≠ 7#5) (c : r ≠ 9#5) (d : r ≠ 28#5) :
      out.reg r = start.reg r := by
    rw [done, Crypto.RISCV64.reg_advance]
    exact body.regs r a b c d
  have source : out.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 n := by
    rw [done, Crypto.RISCV64.reg_advance, show cp.reg 9#5 = _ from body.source, src]
  have outMem : out.mem = cp.mem := by rw [done, Crypto.RISCV64.memory_advance]
  refine ⟨⟨source, (same 8 (by decide) (by decide) (by decide) (by decide)).trans e.2.2.2.2.2.1,
    (same 18 (by decide) (by decide) (by decide) (by decide)).trans
      (e.2.2.2.1.trans (congrArg (fun x => s.reg 18#5 - x) g.count)),
    (same 19 (by decide) (by decide) (by decide) (by decide)).trans
      (e.2.2.1.trans (congrArg (fun x => s.reg 19#5 + x) g.count)),
    (same 2 (by decide) (by decide) (by decide) (by decide)).trans e.2.2.2.2.2.2.1, ?_, ?_⟩, ?_⟩
  · intro i hi
    have byte := body.copied i hi
    rw [dst, src, mem] at byte
    rw [outMem]
    exact byte
  · intro p outer
    have kept := body.outside p
    rw [dst, mem] at kept
    rw [outMem]
    exact kept outer
  · change out.pc = _
    rw [done, Crypto.RISCV64.pc_advance, show cp.pc = _ from body.pc, pc, g.pc]
    simp only [BitVec.add_assoc]
    rfl

theorem refill_routed_effect {base : Addr} {s : CPU} {n : Nat} (g : RefillPlan base s n) :
    RefillCopyResult s (refillRouted s n) n ∧
      (refillRouted s n).pc = base +
        (if (s.reg 19#5 + BitVec.ofNat 64 n).toNat < 128 then 190#64 else 114#64) := by
  obtain ⟨fx, pc⟩ := refill_copy_effect g
  have h : refillRouted s n = _ := refill_gate_effect (refillCopyDone s n)
  have keep (r : Reg) (a : r ≠ 5#5) :
      (refillRouted s n).reg r = (refillCopyDone s n).reg r := by
    rw [h, Crypto.RISCV64.reg_put, if_neg a, Crypto.RISCV64.reg_advance]
    by_cases z : r = 0#5
    · subst r
      simp [show (refillCopyDone s n).reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero _]
    · simp [z]
  have mem : (refillRouted s n).mem = (refillCopyDone s n).mem := by
    rw [h, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  refine ⟨⟨(keep 9 (by decide)).trans fx.source, (keep 8 (by decide)).trans fx.context,
    (keep 18 (by decide)).trans fx.remaining, (keep 19 (by decide)).trans fx.filled,
    (keep 2 (by decide)).trans fx.stack, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [mem]
    exact fx.copied i hi
  · intro p hi
    rw [mem]
    exact fx.outside p hi
  · rw [h, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, fx.filled]
    split <;> simp only [BitVec.add_assoc] <;> rfl

def refillKnown : List Reg := [0, 2, 8, 9, 18, 19]
private def comparedKnown : List Reg := [0, 2, 6, 8, 9, 18, 19]
private def selectedKnown := (publicPath refillSelect comparedKnown).getD []
private def preparedKnown := (publicPath refillArgs comparedKnown).getD []

theorem compared_effect (s : CPU) :
    execute refillCompare s =
      (s.advance (if (s.reg 18#5).toNat < (room s).toNat then 12 else 14)).put 6#5 (room s) := by
  by_cases h : s.regs[18].toNat < (128#64 - s.regs[19]).toNat <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h <;>
    simp (config := {decide := true}) [room, refillCompare, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Branch.taken, CPU.put, CPU.advance, CPU.reg, BitVec.ult, BitVec.toNat_sub,
      h, BitVec.add_assoc]

private theorem compare_observed (s : CPU) :
    observePolyCode refillCompare s =
      [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4], [Access.fetch (s.pc + 8#64) 4]] := by
  simp [observePolyCode, refillCompare, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, BitVec.add_assoc]

theorem refill_setup_matched {a b : BorrowScope} {s t : CPU}
    (left : RefillPlacement s) (right : RefillPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow refillKnown s t) :
    ∃ es, BorrowedSailTrace a.protected s es (refillCopyStart s) ∧
      BorrowedSailTrace b.protected t es (refillCopyStart t) ∧
      PublicFlow [0, 2, 6, 7, 9] (refillCopyStart s) (refillCopyStart t) ∧ es.length ≤ 32 := by
  have selFlow : publicPath refillSelect comparedKnown = some selectedKnown := by decide +kernel
  have argFlow : publicPath refillArgs comparedKnown = some preparedKnown := by decide +kernel
  have known : ∀ r : Reg, r ∈ comparedKnown → r ∈ selectedKnown := by decide +kernel
  have subset : ∀ r : Reg, r ∈ ([0, 2, 6, 7, 9] : List Reg) → r ∈ preparedKnown := by decide +kernel
  have both : (s.reg 18#5).toNat < (room s).toNat ↔ (t.reg 18#5).toNat < (room t).toNat := by
    rw [show s.reg 18#5 = t.reg 18#5 from same.regs 18 (by decide), room, room,
      show s.reg 19#5 = t.reg 19#5 from same.regs 19 (by decide)]
  have ram : room s = room t := congrArg (fun x : Addr => 128#64 - x) (same.regs 19 (by decide))
  have test : PublicFlow comparedKnown (execute refillCompare s) (execute refillCompare t) := by
    rw [compared_effect s, compared_effect t]
    refine ⟨?_, ?_⟩
    · simp only [Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, same.pc, both]
    · intro r seen
      rw [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_put, ram]
      by_cases x : r = 6#5
      · simp [x]
      · by_cases z : r = 0#5
        · simp [z]
        · simp only [if_neg x, if_neg (show r ≠ 0 from z), Crypto.RISCV64.reg_advance]
          exact same.regs r (by
            simp only [comparedKnown, List.mem_cons, List.not_mem_nil, or_false] at seen
            rcases seen with p | p | p | p | p | p | p
            all_goals subst r
            all_goals first | decide | contradiction)
  have observations : observePolyCode refillCompare s = observePolyCode refillCompare t := by
    rw [compare_observed, compare_observed, same.pc]
  have cs := borrowedSegment_observed left.compare refill_checked.1.1 refill_checked.1.2 refillCompare_decode rs
  have ct := borrowedSegment_observed right.compare refill_checked.1.1 refill_checked.1.2 refillCompare_decode rt
  rw [← observations] at ct
  have prep : ∃ es, BorrowedSailTrace a.protected s es (refillSelected s) ∧
      BorrowedSailTrace b.protected t es (refillSelected t) ∧
      PublicFlow comparedKnown (refillSelected s) (refillSelected t) ∧ es.length ≤ 16 := by
    by_cases h : (s.reg 18#5).toNat < (room s).toNat
    · have k := both.mp h
      obtain ⟨_, ls, lt, finish, selectCost⟩ := borrowedSegment_matchedPublic_count (left.select h) (right.select k)
        (rs.preserved cs.permissions) (rt.preserved ct.permissions)
        refill_checked.2.1.1 refill_checked.2.1.2 refillSelect_decode selFlow test
      simpa only [refillSelected, if_pos h, if_pos k] using
        (show ∃ es, BorrowedSailTrace a.protected s es (execute refillSelect (execute refillCompare s)) ∧
          BorrowedSailTrace b.protected t es (execute refillSelect (execute refillCompare t)) ∧ _ from
          ⟨_, cs.append ls, ct.append lt, ⟨finish.pc, fun r hr => finish.regs r (known r hr)⟩, by
            rw [List.length_append, selectCost, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
            decide +kernel⟩)
    · have k := fun x => h (both.mpr x)
      exact ⟨_, by simpa only [refillSelected, if_neg h] using cs,
        by simpa only [refillSelected, if_neg k] using ct,
        by simpa only [refillSelected, if_neg h, if_neg k] using test, by
          rw [Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
          decide +kernel⟩
  obtain ⟨_, ls, lt, argsReady, prepCost⟩ := prep
  obtain ⟨_, argsS, argsT, args, argsCost⟩ := borrowedSegment_matchedPublic_count left.args right.args
    (rs.preserved ls.permissions) (rt.preserved lt.permissions)
    refill_checked.2.2.1.1 refill_checked.2.2.1.2 refillArgs_decode argFlow argsReady
  refine ⟨_, ls.append argsS, lt.append argsT, ⟨args.pc, fun r hr => args.regs r (subset r hr)⟩, ?_⟩
  rw [List.length_append, argsCost]
  have : refillArgs.length ≤ 16 := by decide +kernel
  omega

theorem refill_routed_matched {base : Addr} {a b : BorrowScope} {s t : CPU} {n : Nat}
    (left : RefillPlan base s n) (right : RefillPlan base t n)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow refillKnown s t) :
    ∃ es, BorrowedSailTrace a.protected s es (refillRouted s n) ∧
      BorrowedSailTrace b.protected t es (refillRouted t n) ∧ es.length ≤ 32 * n + 48 := by
  obtain ⟨_, ss, st, publicState, setupCost⟩ := refill_setup_matched left.start right.start rs rt same
  obtain ⟨_, ls, lt, copyCost⟩ := tailCopy_sailTracePublic n left.copy right.copy
    (rs.preserved ss.permissions) (rt.preserved st.permissions) publicState
  have sPath := ss.append ls
  have tPath := st.append lt
  obtain ⟨S, sPC⟩ := refill_copy_effect left
  obtain ⟨T, tPC⟩ := refill_copy_effect right
  have filled : (refillCopyDone s n).reg 19#5 = (refillCopyDone t n).reg 19#5 :=
    S.filled.trans ((congrArg (· + BitVec.ofNat 64 n) (same.regs 19 (by decide))).trans T.filled.symm)
  have flow : PublicFlow [0, 19] (refillCopyDone s n) (refillCopyDone t n) := by
    refine ⟨sPC.trans tPC.symm, ?_⟩
    intro r m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact filled
  have gateFlow : publicPath refillGate [0, 19] = some ((publicPath refillGate [0, 19]).getD []) :=
    by decide +kernel
  obtain ⟨_, gs, gt, _, gateCost⟩ := borrowedSegment_matchedPublic_count left.gate right.gate
    (rs.preserved sPath.permissions) (rt.preserved tPath.permissions)
    refillGate_checked.1 refillGate_checked.2 refillGate_decode gateFlow flow
  refine ⟨_, sPath.append gs, tPath.append gt, ?_⟩
  simp only [List.length_append, gateCost]
  have : refillGate.length ≤ 15 := by decide +kernel
  omega

structure PartialRefill (base : Addr) (entry s : CPU) (n : Nat) where
  refill : RefillPlan base s n
  underfilled : (s.reg 19#5 + BitVec.ofNat 64 n).toNat < 128
  close : ReturnPlacement entry (refillRouted s n)

theorem partial_refill_returns {base : Addr} {a b : BorrowScope} {entryS entryT s t : CPU} {n : Nat}
    (left : PartialRefill base entryS s n) (right : PartialRefill base entryT t n)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow refillKnown s t) :
    let outS := finish (refillRouted s n)
    let outT := finish (refillRouted t n)
    ∃ es, BorrowedSailTrace a.protected s es outS ∧ BorrowedSailTrace b.protected t es outT ∧
      ReturnResult entryS (refillRouted s n) outS ∧ ReturnResult entryT (refillRouted t n) outT ∧
      (∀ i < n, outS.mem.read8 (s.reg 8#5 + 72#64 + s.reg 19#5 + BitVec.ofNat 64 i) =
        s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 i)) ∧
      (∀ p, n ≤ (p - (s.reg 8#5 + 72#64 + s.reg 19#5)).toNat → outS.mem.cells p = s.mem.cells p) ∧
      (∀ i < n, outT.mem.read8 (t.reg 8#5 + 72#64 + t.reg 19#5 + BitVec.ofNat 64 i) =
        t.mem.read8 (t.reg 9#5 + BitVec.ofNat 64 i)) ∧
      (∀ p, n ≤ (p - (t.reg 8#5 + 72#64 + t.reg 19#5)).toNat → outT.mem.cells p = t.mem.cells p) := by
  obtain ⟨_, ls, lt, _⟩ := refill_routed_matched left.refill right.refill rs rt same
  obtain ⟨x, xp⟩ := refill_routed_effect left.refill
  obtain ⟨y, yp⟩ := refill_routed_effect right.refill
  rw [if_pos left.underfilled] at xp
  rw [if_pos right.underfilled] at yp
  have flow : PublicFlow [0, 2] (refillRouted s n) (refillRouted t n) := by
    refine ⟨xp.trans yp.symm, fun r h => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact x.stack.trans ((same.regs 2 (by decide)).trans y.stack.symm)
  obtain ⟨_, es, et, _⟩ := return_matched left.close right.close (rs.preserved ls.permissions)
    (rt.preserved lt.permissions) flow
  have abiS := (return_exact (scope := a) left.close).2
  have abiT := (return_exact (scope := b) right.close).2
  refine ⟨_, ls.append es, lt.append et, abiS, abiT, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [abiS.memory]
    exact x.copied i hi
  · intro p hp
    rw [abiS.memory]
    exact x.outside p hp
  · intro i hi
    rw [abiT.memory]
    exact y.copied i hi
  · intro p hp
    rw [abiT.memory]
    exact y.outside p hp

end Crypto.SHA512Update.RISCV64
