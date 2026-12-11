import Proofs.SHA512Update.RISCV64UnalignedControl

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64.Caller (UpdateTailPlacement tailStart tailEnd tailReturned)
open Crypto.SHA512OneShot.RISCV64 (TailCopyPlacement tailCopy_sailTracePublic tailCopySetup_effect)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)

def slowExit (s : CPU) := execute slowGate s

theorem slow_exit_effect {s : CPU} {base : Addr} (pc : s.pc = base + 222#64) (short : (s.reg 18#5).toNat < 128) :
    let t := slowExit s
    t.pc = base + 162#64 ∧ t.mem = s.mem ∧ t.reg 9#5 = s.reg 9#5 ∧ t.reg 8#5 = s.reg 8#5 ∧
      t.reg 18#5 = s.reg 18#5 ∧ t.reg 2#5 = s.reg 2#5 := by
  dsimp only [slowExit]
  rw [slow_gate_effect s, if_pos short]
  constructor
  · change s.pc + (-60#64) = _
    rw [pc, BitVec.add_assoc]
    rfl
  · simp (config := {decide := true}) [CPU.reg, CPU.put]

theorem slow_rounds_controls {base : Addr} {s : CPU} (n : Nat)
    (admit : ∀ i < n, SlowRound base (slowRounds s i)) :
    let out := slowRounds s n
    out.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 (128 * n) ∧
      (out.reg 18#5).toNat = (s.reg 18#5).toNat - 128 * n ∧
      out.reg 8#5 = s.reg 8#5 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.pc ∧
      128 * n ≤ (s.reg 18#5).toNat := by
  induction n with
  | zero => simp [slowRounds]
  | succ n ih =>
    have g := admit n (by omega)
    obtain ⟨source, length, context, stack, cursor, bound⟩ := ih (fun i b => admit i (by omega))
    have h := slow_control_effect g
    have room := g.enough
    rw [length] at room
    refine ⟨?_, ?_, h.context.trans context, h.stack.trans stack, h.pc.trans cursor, by omega⟩
    · change (slowNext (slowRounds s n)).reg 9#5 = _
      rw [h.source, source, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
    · change ((slowNext (slowRounds s n)).reg 18#5).toNat = _
      rw [h.remaining, BitVec.toNat_sub_of_le (by exact g.enough), length]
      change (s.reg 18#5).toNat - 128 * n - 128 = _
      omega

structure SlowFinish (base : Addr) (entry s : CPU) (n : Nat) where
  pc : s.pc = base + 222#64
  short : (s.reg 18#5).toNat < 128
  size : n = (s.reg 18#5).toNat
  gate : SegmentAccess slowGateImage slowGate s (slowExit s)
  tail : UpdateTailPlacement (slowExit s) n
  apart : ∀ i < n, n ≤ ((s.reg 9#5 + BitVec.ofNat 64 i) - (s.reg 8#5 + 72#64)).toNat
  stack : (tailEnd (slowExit s) n).reg 2#5 = entry.reg 2#5 - 112#64
  even : (entry.reg 1#5).toNat % 2 = 0
  words : ∀ i : Fin 13, let stop := tailEnd (slowExit s) n
    stop.mem.read64 (stop.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = entry.reg (frameSlot i.val).register

theorem slow_exit_returns {base : Addr} {scope : BorrowScope} {entry s : CPU} {n : Nat}
    (g : SlowFinish base entry s n) :
    let t := slowExit s
    let out := tailReturned t n
    ScopedPolyPhase scope s out ∧ ReturnResult entry (tailEnd t n) out ∧
      (∀ i : Fin n, out.mem.read8 (s.reg 8#5 + 72#64 + BitVec.ofNat 64 i.val) =
        s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n ≤ (p - (s.reg 8#5 + 72#64)).toNat → out.mem.cells p = s.mem.cells p) := by
  have stage := ScopedPolyPhase.segment (scope := scope) g.gate
    slowGate_checked.1 slowGate_checked.2 slowGate_decode
  obtain ⟨_, mem, source, context, remaining, _⟩ := slow_exit_effect g.pc g.short
  have setup := tailCopySetup_effect (slowExit s)
  have amount : (tailStart (slowExit s)).reg 6#5 = BitVec.ofNat 64 n := by
    rw [show (tailStart (slowExit s)).reg 6#5 = _ from setup.bytes, remaining, g.size,
      BitVec.ofNat_toNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt g.short]
    simp
  have fit : n ≤ 127 := by have := g.short; rw [g.size]; omega
  have apart : ∀ i < n, n ≤ ((tailStart (slowExit s)).reg 9#5 + BitVec.ofNat 64 i -
      (tailStart (slowExit s)).reg 7#5).toNat := by
    intro i hi
    rw [show (tailStart (slowExit s)).reg 9#5 = _ from setup.source,
      show (tailStart (slowExit s)).reg 7#5 = _ from setup.destination, context, source]
    exact g.apart i hi
  obtain ⟨suffix, result, bytes, frame⟩ := tail_returns (scope := scope) g.tail fit amount apart g.stack g.even g.words
  refine ⟨stage.trans suffix, result, ?_, ?_⟩
  · intro i
    simpa only [context, source, mem] using bytes i
  · intro p h
    simpa only [context, mem] using frame p (by simpa only [context] using h)

theorem tail_return_matched {a b : BorrowScope} {entryS entryT s t : CPU} {n : Nat}
    (left : UpdateTailPlacement s n) (right : UpdateTailPlacement t n)
    (endS : ReturnPlacement entryS (tailEnd s n)) (endT : ReturnPlacement entryT (tailEnd t n))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow slowKnown s t)
    (spS : (tailEnd s n).reg 2#5 = s.reg 2#5) (spT : (tailEnd t n).reg 2#5 = t.reg 2#5)
    (pc : (tailEnd s n).pc = (tailEnd t n).pc) :
    ∃ es, BorrowedSailTrace a.protected s es (tailReturned s n) ∧
      BorrowedSailTrace b.protected t es (tailReturned t n) ∧ es.length ≤ 32 * n + 48 := by
  have flow : publicPath seedUpdateCopySetup slowKnown = some ((publicPath seedUpdateCopySetup slowKnown).getD []) :=
    by decide +kernel
  obtain ⟨_, startS, startT, publicState, setupCost⟩ := borrowedSegment_matchedPublic_count left.setup right.setup rs rt
    copySetup_checked.1 copySetup_checked.2 copySetup_decode flow same
  have x := tailCopySetup_effect s
  have y := tailCopySetup_effect t
  have copyPublic : PublicFlow [0, 2, 6, 7, 9] (tailStart s) (tailStart t) := by
    refine ⟨publicState.pc, fun r h => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact x.stack.trans ((same.regs 2 (by decide)).trans y.stack.symm)
    · exact x.bytes.trans ((congrArg (· &&& 127#64) (same.regs 18 (by decide))).trans y.bytes.symm)
    · exact x.destination.trans ((congrArg (· + 72#64) (same.regs 8 (by decide))).trans y.destination.symm)
    · exact x.source.trans ((same.regs 9 (by decide)).trans y.source.symm)
  let cs : TailCopyPlacement (tailStart s) n := ⟨fun i => left.guard i.val (by omega), fun i => left.move i.val i.isLt⟩
  let ct : TailCopyPlacement (tailStart t) n := ⟨fun i => right.guard i.val (by omega), fun i => right.move i.val i.isLt⟩
  obtain ⟨_, copyS, copyT, copyCost⟩ := tailCopy_sailTracePublic n cs ct
    (rs.preserved startS.permissions) (rt.preserved startT.permissions) copyPublic
  have upS := startS.append copyS
  have upT := startT.append copyT
  have compare : PublicFlow [0, 2] (tailEnd s n) (tailEnd t n) := by
    refine ⟨pc, fun r h => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact spS.trans ((same.regs 2 (by decide)).trans spT.symm)
  obtain ⟨_, rs', rt', retCost⟩ := return_matched endS endT
    (rs.preserved upS.permissions) (rt.preserved upT.permissions) compare
  refine ⟨_, upS.append rs', upT.append rt', ?_⟩
  simp only [List.length_append, setupCost]
  have : seedUpdateCopySetup.length ≤ 15 := by decide +kernel
  omega

private theorem tail_exit_geometry {base : Addr} {entry s : CPU} {n : Nat} (g : SlowFinish base entry s n) :
    (tailEnd (slowExit s) n).pc = base + 190#64 ∧
      (tailEnd (slowExit s) n).reg 2#5 = (slowExit s).reg 2#5 := by
  let t := slowExit s
  let start := tailStart t
  let cp := runSeedCopy start n
  obtain ⟨pc, _, source, context, remaining, _⟩ := slow_exit_effect g.pc g.short
  have setup := tailCopySetup_effect t
  have amount : start.reg 6#5 = BitVec.ofNat 64 n := by
    rw [show start.reg 6#5 = _ from setup.bytes, remaining, g.size, BitVec.ofNat_toNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt g.short]
    simp
  have fit : n ≤ 128 := by have := g.short; rw [g.size]; omega
  have apart : ∀ i < n, n ≤ (start.reg 9#5 + BitVec.ofNat 64 i - start.reg 7#5).toNat := by
    intro i hi
    rw [show start.reg 9#5 = _ from setup.source, show start.reg 7#5 = _ from setup.destination, source, context]
    exact g.apart i hi
  have loop := Crypto.SHA512OneShot.RISCV64.runTailCopy_result start n fit amount apart n (Nat.le_refl _)
  have zero : cp.reg 6#5 = 0#64 := by rw [show cp.reg 6#5 = _ from loop.count, Nat.sub_self]
  have endPC : tailEnd t n = cp.advance 20 := seedCopyGuard_out cp zero
  rw [endPC, Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_advance, show cp.pc = _ from loop.pc,
    show start.pc = _ from setup.cursor]
  exact ⟨by rw [pc]; simp only [BitVec.add_assoc]; rfl,
    (loop.regs 2#5 (by decide) (by decide) (by decide) (by decide)).trans setup.stack⟩

theorem slow_exit_matched {base : Addr} {a b : BorrowScope} {entryS entryT s t : CPU} {n : Nat}
    (left : SlowFinish base entryS s n) (right : SlowFinish base entryT t n)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow slowKnown s t) :
    ∃ es, BorrowedSailTrace a.protected s es (tailReturned (slowExit s) n) ∧
      BorrowedSailTrace b.protected t es (tailReturned (slowExit t) n) := by
  let known := (publicPath slowGate slowKnown).getD []
  have flow : publicPath slowGate slowKnown = some known := by decide +kernel
  have subset : ∀ r ∈ slowKnown, r ∈ known := by decide +kernel
  obtain ⟨_, gs, gt, exit, _⟩ := borrowedSegment_matchedPublic_count left.gate right.gate
    rs rt slowGate_checked.1 slowGate_checked.2 slowGate_decode flow same
  have closeS : ReturnPlacement entryS (tailEnd (slowExit s) n) :=
    ⟨left.tail.status, left.tail.restore, left.stack, left.even, left.words⟩
  have closeT : ReturnPlacement entryT (tailEnd (slowExit t) n) :=
    ⟨right.tail.status, right.tail.restore, right.stack, right.even, right.words⟩
  obtain ⟨ps, spS⟩ := tail_exit_geometry left
  obtain ⟨pt, spT⟩ := tail_exit_geometry right
  obtain ⟨_, ls, lt, _⟩ := tail_return_matched left.tail right.tail closeS closeT
    (rs.preserved gs.permissions) (rt.preserved gt.permissions) ⟨exit.pc, fun r h => exit.regs r (subset r h)⟩
    spS spT (ps.trans pt.symm)
  exact ⟨_, gs.append ls, gt.append lt⟩

end Crypto.SHA512Update.RISCV64
