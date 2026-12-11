import Proofs.SHA512Update.RISCV64FullRefill

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg Access Branch Instruction)
open Crypto.Poly1305.RISCV64 (Op execute publicPath PublicFlow)
open Crypto.SHA512Block.RISCV64 (scalar SegmentAccess)
open Crypto.SHA512Blocks.RISCV64 (Subcall returned)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count
  borrowedSegment_observed observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

def slowGated (s : CPU) := execute slowGate s
def slowStarted (s : CPU) := execute slowSetup (slowGated s)
def slowCopied (s : CPU) := unalignedPrefix (slowStarted s) 128
def slowPrepared (s : CPU) := execute slowAdvance (slowCopied s)
def slowEntered (s : CPU) := BufferSite.unaligned.enter (slowPrepared s)
def slowReturned (s : CPU) := returned (slowEntered s) 1
def slowNext (s : CPU) := execute slowBack (slowReturned s)

structure SlowRound (base : Addr) (s : CPU) : Prop where
  atHead : s.pc = base + 222#64
  enough : 128 ≤ (s.reg 18#5).toNat
  disjoint : ∀ i < 128, 128 ≤ (s.reg 9#5 + BitVec.ofNat 64 i - (s.reg 8#5 + 72#64)).toNat
  gate : SegmentAccess slowGateImage slowGate s (slowGated s)
  setup : SegmentAccess slowSetupImage slowSetup (slowGated s) (slowStarted s)
  copy : UnalignedPlacement (slowStarted s)
  advance : SegmentAccess slowAdvanceImage slowAdvance (slowCopied s) (slowPrepared s)
  compress : BufferPlacement .unaligned (slowPrepared s)
  back : SegmentAccess slowBackImage slowBack (slowReturned s) (slowNext s)

private theorem reg_put_other {s : CPU} {dst r : Reg} {v : Addr} (h : r ≠ dst) :
    (s.put dst v).reg r = s.reg r := by
  rw [Crypto.RISCV64.reg_put, if_neg h]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

theorem slow_start {s : CPU} (h : 128 ≤ (s.reg 18#5).toNat) :
    let u := slowStarted s
    u.pc = s.pc + 12#64 ∧ u.mem = s.mem ∧
      u.reg 5#5 = 128#64 ∧ u.reg 7#5 = s.reg 8#5 + 72#64 ∧
      ∀ r : Reg, r ≠ 5#5 → r ≠ 7#5 → u.reg r = s.reg r := by
  have gate : slowGated s = (s.advance 8).put 5#5 128#64 := by
    unfold slowGated
    rw [slow_gate_effect, if_neg (Nat.not_lt.mpr h)]
    rfl
  have init : slowStarted s = ((slowGated s).advance 4).put 7#5 ((slowGated s).reg 8#5 + 72#64) :=
    slow_setup_effect (slowGated s)
  have keep (r : Reg) (a : r ≠ 5#5) : (slowGated s).reg r = s.reg r := by
    rw [gate, reg_put_other a, Crypto.RISCV64.reg_advance]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [init, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, gate,
      Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc]
    rfl
  · rw [init, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, gate,
      Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  · rw [init, reg_put_other (by decide : (5#5 : Reg) ≠ 7#5), Crypto.RISCV64.reg_advance,
      gate, Crypto.RISCV64.reg_put, if_pos rfl, if_neg (by decide : (5#5 : Reg) ≠ 0)]
  · rw [init, Crypto.RISCV64.reg_put, if_pos rfl, if_neg (by decide : (7#5 : Reg) ≠ 0), keep 8#5 (by decide)]
  · intro r a b
    rw [init, reg_put_other b, Crypto.RISCV64.reg_advance, keep r a]

private theorem slow_copy {base : Addr} {s : CPU} (h : SlowRound base s) :
    UnalignedCopy (slowStarted s) (slowCopied s) 128 := by
  have u := slow_start h.enough
  refine unaligned_prefix_effect (slowStarted s) u.2.2.1 ?_ 128 (by decide)
  intro i hi
  rw [u.2.2.2.2 9#5 (by decide) (by decide), u.2.2.2.1]
  exact h.disjoint i hi

structure SlowCopyResult (s out : CPU) : Prop where
  source : out.reg 9#5 = s.reg 9#5 + 128#64
  remaining : out.reg 18#5 = s.reg 18#5 - 128#64
  context : out.reg 8#5 = s.reg 8#5
  stack : out.reg 2#5 = s.reg 2#5
  copied : ∀ i < 128, out.mem.read8 (s.reg 8#5 + 72#64 + BitVec.ofNat 64 i) =
    s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 i)
  outside : ∀ p, 128 ≤ (p - (s.reg 8#5 + 72#64)).toNat → out.mem.cells p = s.mem.cells p

theorem slow_copy_effect {base : Addr} {s : CPU} (g : SlowRound base s) :
    SlowCopyResult s (slowPrepared s) ∧ (slowPrepared s).pc = base + 256#64 := by
  have u := slow_start g.enough
  have byte := slow_copy g
  have prep : slowPrepared s = ((slowCopied s).advance 4).put 18#5 ((slowCopied s).reg 18#5 - 128#64) :=
    slow_advance_effect (slowCopied s)
  have keep (r : Reg) (a : r ≠ 18#5) :
      (slowPrepared s).reg r = (slowCopied s).reg r := by rw [prep, reg_put_other a, Crypto.RISCV64.reg_advance]
  have prior (r : Reg) (a : r ≠ 5#5) (b : r ≠ 7#5) (c : r ≠ 9#5) (d : r ≠ 28#5) :
      (slowCopied s).reg r = s.reg r := (byte.regs r a b c d).trans (u.2.2.2.2 r a b)
  have mem : (slowPrepared s).mem = (slowCopied s).mem := by
    rw [prep, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  have source := u.2.2.2.2 9#5 (by decide) (by decide)
  refine ⟨⟨?_, ?_, (keep 8#5 (by decide)).trans (prior 8#5 (by decide) (by decide) (by decide) (by decide)),
    (keep 2#5 (by decide)).trans (prior 2#5 (by decide) (by decide) (by decide) (by decide)), ?_, ?_⟩, ?_⟩
  · rw [keep 9#5 (by decide), byte.source, source]
  · rw [prep, Crypto.RISCV64.reg_put, if_pos rfl, if_neg (by decide : (18#5 : Reg) ≠ 0), prior 18#5 (by decide) (by decide) (by decide) (by decide)]
  · intro i hi
    have data := byte.copied i hi
    rw [u.2.2.2.1, source, u.2.1] at data
    rw [mem]
    exact data
  · intro p hp
    have outside := byte.outside p
    rw [u.2.2.2.1, u.2.1] at outside
    rw [mem]
    exact outside hp
  · rw [prep, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, byte.cursor, u.1, g.atHead]
    simp only [BitVec.add_assoc]
    rfl

structure SlowControlResult (s out : CPU) : Prop where
  pc : out.pc = s.pc
  stack : out.reg 2#5 = s.reg 2#5
  context : out.reg 8#5 = s.reg 8#5
  source : out.reg 9#5 = s.reg 9#5 + 128#64
  remaining : out.reg 18#5 = s.reg 18#5 - 128#64
  memory : out.mem = (slowReturned s).mem

private theorem cursor_projection {X : Type} {s t : CPU} {p : Addr} (f : CPU → X)
    (projection : ∀ u : CPU, ∀ v : Addr, f {u with pc := v} = f u) (h : s = {t with pc := p}) :
    f s = f t := (congrArg f h).trans (projection t p)

set_option maxRecDepth 8192 in
theorem slow_control_effect {base : Addr} {s : CPU} (g : SlowRound base s) :
    SlowControlResult s (slowNext s) := by
  obtain ⟨copy, pos⟩ := slow_copy_effect g
  obtain ⟨abi, pc⟩ := BufferSite.unaligned.resume_effect g.compress pos
  have back : slowNext s = {slowReturned s with pc := (slowReturned s).pc + (-50#64)} :=
    slow_back_effect (slowReturned s)
  have keep (r : Reg) : (slowNext s).reg r = (slowReturned s).reg r :=
    cursor_projection (fun u => u.reg r) (by intros; rfl) back
  refine ⟨?_, (keep 2).trans (abi.stack.trans copy.stack), (keep 8).trans (abi.context.trans copy.context),
    (keep 9).trans (abi.source.trans copy.source), (keep 18).trans (abi.remaining.trans copy.remaining), ?_⟩
  · refine (congrArg CPU.pc back).trans ?_
    change (slowReturned s).pc + (-50#64) = s.pc
    rw [show (slowReturned s).pc = base + 272#64 from pc, g.atHead, BitVec.add_assoc]
    rfl
  · exact cursor_projection CPU.mem (by intros; rfl) back

def slowKnown : List Reg := [0, 2, 8, 9, 18]
private def copyKnown : List Reg := [0, 2, 5, 7, 8, 9, 18]
private def copiedKnown := (publicPath unalignedByte copyKnown).getD []
private def gatedKnown := (publicPath slowGate slowKnown).getD []
private def setupKnown := (publicPath slowSetup gatedKnown).getD []

set_option maxRecDepth 8192 in
theorem slow_copy_matched {a b : BorrowScope} {s t : CPU} (left : UnalignedPlacement s)
    (right : UnalignedPlacement t) (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow copyKnown s t) (n : Nat) (bound : n ≤ 128) :
    ∃ es, BorrowedSailTrace a.protected s es (unalignedPrefix s n) ∧
      BorrowedSailTrace b.protected t es (unalignedPrefix t n) ∧
      PublicFlow copyKnown (unalignedPrefix s n) (unalignedPrefix t n) ∧ es.length ≤ 16 * n := by
  have flow : publicPath unalignedByte copyKnown = some copiedKnown := by decide +kernel
  have retained : ∀ r ∈ copyKnown, r ∈ copiedKnown := by decide +kernel
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ i ih =>
    obtain ⟨_, oldS, oldT, valid, pastCost⟩ := ih (by omega)
    obtain ⟨_, byteS, byteT, control, byteCost⟩ := borrowedSegment_matchedPublic_count
      (left.byte i (by omega)) (right.byte i (by omega)) (rs.preserved oldS.permissions)
      (rt.preserved oldT.permissions) unaligned_checked.1 unaligned_checked.2 unalignedByte_decode flow valid
    refine ⟨_, oldS.append byteS, oldT.append byteT, ⟨control.pc, fun r h => control.regs r (retained r h)⟩, ?_⟩
    simp only [List.length_append, byteCost]
    have : unalignedByte.length ≤ 16 := by decide +kernel
    omega

set_option maxRecDepth 8192 in
theorem slow_round_matched {a b : BorrowScope} {base : Addr} {s t : CPU}
    (left : SlowRound base s) (right : SlowRound base t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow slowKnown s t) :
    ∃ es, BorrowedSailTrace a.protected s es (slowNext s) ∧ BorrowedSailTrace b.protected t es (slowNext t) ∧
      PublicFlow slowKnown (slowNext s) (slowNext t) ∧ es.length ≤ 19000 := by
  have gateFlow : publicPath slowGate slowKnown = some gatedKnown := by decide +kernel
  have setupFlow : publicPath slowSetup gatedKnown = some setupKnown := by decide +kernel
  have known : ∀ r ∈ copyKnown, r ∈ setupKnown := by decide +kernel
  have advanceFlow : publicPath slowAdvance copyKnown = some ((publicPath slowAdvance copyKnown).getD []) :=
    by decide +kernel
  have coreKnown : ∀ r ∈ ([0, 2, 8] : List Reg), r ∈ (publicPath slowAdvance copyKnown).getD [] :=
    by decide +kernel
  obtain ⟨_, gateS, gateT, check, gateCost⟩ := borrowedSegment_matchedPublic_count left.gate right.gate
    rs rt slowGate_checked.1 slowGate_checked.2 slowGate_decode gateFlow same
  obtain ⟨_, setupS, setupT, setup, setupCost⟩ := borrowedSegment_matchedPublic_count left.setup right.setup
    (rs.preserved gateS.permissions) (rt.preserved gateT.permissions) slowSetup_checked.1 slowSetup_checked.2
    slowSetup_decode setupFlow check
  have ss := gateS.append setupS
  have st := gateT.append setupT
  obtain ⟨_, bytesS, bytesT, afterCopy, copyCost⟩ := slow_copy_matched left.copy right.copy
    (rs.preserved ss.permissions) (rt.preserved st.permissions) ⟨setup.pc, fun r h => setup.regs r (known r h)⟩
    128 (by decide)
  have copyS := ss.append bytesS
  have copyT := st.append bytesT
  obtain ⟨_, advS, advT, afterAdv, advCost⟩ := borrowedSegment_matchedPublic_count left.advance right.advance
    (rs.preserved copyS.permissions) (rt.preserved copyT.permissions) slowAdvance_checked.1 slowAdvance_checked.2
    slowAdvance_decode advanceFlow afterCopy
  have startS := copyS.append advS
  have startT := copyT.append advT
  obtain ⟨_, coreS, coreT, coreCost⟩ := BufferSite.unaligned.compression_matched left.compress.args right.compress.args
    left.compress.dispatch right.compress.dispatch left.compress.compressor right.compress.compressor
    (rs.preserved startS.permissions) (rt.preserved startT.permissions) ⟨afterAdv.pc, fun r h => afterAdv.regs r (coreKnown r h)⟩
  have callS := startS.append coreS
  have callT := startT.append coreT
  have xs : (slowReturned s).pc = base + 272#64 :=
    (BufferSite.unaligned.resume_effect left.compress (slow_copy_effect left).2).2
  have xt : (slowReturned t).pc = base + 272#64 :=
    (BufferSite.unaligned.resume_effect right.compress (slow_copy_effect right).2).2
  have backEvents (u : CPU) : observePolyCode slowBack u = [[Access.fetch u.pc 2]] := rfl
  have events : observePolyCode slowBack (slowReturned s) = observePolyCode slowBack (slowReturned t) := by
    rw [backEvents, backEvents, xs, xt]
  have backS := borrowedSegment_observed left.back slowBack_checked.1 slowBack_checked.2
    slowBack_decode (rs.preserved callS.permissions)
  have backT := borrowedSegment_observed right.back slowBack_checked.1 slowBack_checked.2
    slowBack_decode (rt.preserved callT.permissions)
  rw [← events] at backT
  have x := slow_control_effect left
  have y := slow_control_effect right
  refine ⟨_, callS.append backS, callT.append backT, ⟨x.pc.trans (same.pc.trans y.pc.symm), ?_⟩, ?_⟩
  · intro r h
    simp only [slowKnown, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact x.stack.trans ((same.regs 2 (by decide)).trans y.stack.symm)
    · exact x.context.trans ((same.regs 8 (by decide)).trans y.context.symm)
    · exact x.source.trans ((congrArg (· + 128#64) (same.regs 9 (by decide))).trans y.source.symm)
    · exact x.remaining.trans ((congrArg (· - 128#64) (same.regs 18 (by decide))).trans y.remaining.symm)
  · simp only [List.length_append, gateCost, setupCost, advCost, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
    have : slowGate.length + slowSetup.length + slowAdvance.length + slowBack.length ≤ 482 := by decide +kernel
    omega

def slowRounds (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => slowNext (slowRounds s n)

theorem slow_rounds_matched {a b : BorrowScope} {base : Addr} {s t : CPU} (n : Nat)
    (left : ∀ i < n, SlowRound base (slowRounds s i)) (right : ∀ i < n, SlowRound base (slowRounds t i))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow slowKnown s t) :
    ∃ es, BorrowedSailTrace a.protected s es (slowRounds s n) ∧
      BorrowedSailTrace b.protected t es (slowRounds t n) ∧ PublicFlow slowKnown (slowRounds s n) (slowRounds t n) ∧ es.length ≤ 19000 * n := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ i ih =>
    obtain ⟨_, frontS, frontT, ready, pastCost⟩ := ih (fun j h => left j (by omega)) (fun j h => right j (by omega))
    obtain ⟨_, moveS, moveT, done, moveCost⟩ := slow_round_matched (left i (by omega)) (right i (by omega))
      (rs.preserved frontS.permissions) (rt.preserved frontT.permissions) ready
    refine ⟨_, frontS.append moveS, frontT.append moveT, done, ?_⟩
    simp only [List.length_append]
    omega

end Crypto.SHA512Update.RISCV64
