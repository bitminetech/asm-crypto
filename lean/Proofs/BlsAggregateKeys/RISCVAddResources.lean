import Proofs.BlsAggregateKeys.RISCVAddFrame

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1AddAffine (inputRegion source)
open Crypto.BlsG1AddAffine.RISCV64 (extent poolRegion stackRegion oneRegion ReadWindow WriteWindow)
open Crypto.BlsG1AddAffine.RISCV64.Ambient (Call)
open Crypto.BlsFpFromBytes64.RISCV64 (double_read_window double_write_window add_aligned)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells word_of_same_cells)
open EthLib.Cryptography.Bls (G1 Fp BLSPubkey)

set_option maxRecDepth 24000
set_option maxHeartbeats 6100000

variable {s : Session} {t : Position} {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

theorem Running.readStack (a : Running s t) (x : Addr) (hit : (layoutAt s.cpu).area.Contains x) :
    t.cpu.mem.canRead x 1 = true :=
  (a.grants x (.inr (.inl hit))).2 (s.res.readStack x hit)

theorem Running.writeStack (a : Running s t) (x : Addr) (hit : (layoutAt s.cpu).area.Contains x) :
    t.cpu.mem.canWrite x 1 = true :=
  (a.grants x (.inr (.inl hit))).1.trans (s.res.writeStack x hit)

theorem Adding.aligned (h : Adding s i k p q t) :
    (∀ side, (source (BlsG1AddAffine.RISCV64.layout t.cpu) side).toNat % 8 = 0) ∧
    (BlsG1AddAffine.RISCV64.layout t.cpu).destination.toNat % 8 = 0 ∧
    (stackRegion t.cpu).base.toNat % 8 = 0 := by
  have low := s.low_aligned
  have mul : (layoutAt s.cpu).low.toNat % 8 = 0 := by omega
  refine ⟨?_,?_,?_⟩
  · intro side
    cases side
    · change (BlsG1AddAffine.RISCV64.layout t.cpu).first.toNat % 8 = 0
      rw [h.areas.first];exact mul
    · change (BlsG1AddAffine.RISCV64.layout t.cpu).second.toNat % 8 = 0
      rw [h.areas.second];exact add_aligned (off := 144) mul (by decide)
  · rw [h.areas.destination];exact add_aligned mul (by decide)
  · change (t.cpu.reg 2#5 - 1408#64).toNat % 8 = 0
    rw [h.active.stack]
    have := s.res.stackAlign
    have := s.res.room
    rw [show s.cpu.reg 2#5 - 496#64 - 1408#64 = s.cpu.reg 2#5 - 1904#64 by bv_omega,
      BlsFpFromBytes.StandardRISCV64.stack_sub 1904 (by omega)]
    omega

theorem Adding.admit (h : Adding s i k p q t) (r : AdditionImage s.cpu) :
    ∃ c : Call (addBase s.cpu.pc), c.cpu = t.cpu := by
  have a := h.areas_at
  have run := h.active.running
  have align := h.aligned
  have ov : (oneRegion t.cpu).Valid := by rw [h.one];exact s.res.placed.pool
  have oneHit x (hit : (oneRegion t.cpu).Contains x) : (sc s.cpu).shared x :=
    .inl (.inr (.inr (.inr (h.one ▸ hit))))
  have pool op x (hit : (poolRegion t.cpu op).Contains x) :=
    run.static x (h.constant op x hit)
  have valid (op) : (poolRegion t.cpu op).Valid := by rw [h.pool];exact r.valid op
  have stack x (hit : (stackRegion t.cpu).Contains x) := s.res.separated x (.inl (a.stack_area x hit))
  have out x (hit : (pointRegion (BlsG1AddAffine.RISCV64.layout t.cpu).destination).Contains x) :=
    s.res.separated x (.inl (a.output_area x hit))
  refine ⟨{
    cpu := t.cpu, pc := h.pc, placed := h.placed r
    sourceValid := a.source_valid, outputValid := a.dest_valid, stackValid := a.stack
    poolValid := valid, oneValid := ov, codeValid := fun j => (h.place r).code j |>.noWrap
    stackSource := a.stack_source, stackOutput := a.stack_output
    stackPool := fun op x u => stack x u.1 (h.constant op x u.2)
    stackOne := fun x u => stack x u.1 (oneHit x u.2)
    stackCode := fun j x u => stack x u.1 (h.code j x u.2)
    outPool := fun op x u => out x u.1 (h.constant op x u.2)
    outOne := fun x u => out x u.1 (oneHit x u.2)
    outCode := fun j x u => out x u.1 (h.code j x u.2)
    disjoint := a.apart
    readSource := fun side => double_read_window (a.source_valid side) (align.1 side)
      (fun x u => run.readStack x (a.input_area side x u))
    readStack := double_read_window a.stack align.2.2 (fun x u => run.readStack x (a.stack_area x u))
    readPool := ?_, readOne := ?_
    writeStack := double_write_window a.stack align.2.2 (fun x u => run.writeStack x (a.stack_area x u))
    writeOutput := double_write_window a.dest_valid align.2.1 (fun x u => run.writeStack x (a.output_area x u))
    stackAligned := ?_, returnAligned := ?_, sourceAligned := align.1, outputAligned := align.2.1
    canonical := h.operands.bounded, oneMatches := ?_, modulusMatches := ?_, inverseMatches := ?_
    curveFirst := h.operands.curves.1, curveSecond := h.operands.curves.2
  },rfl⟩
  · intro op
    apply double_read_window (valid op) (by rw [h.pool];exact r.aligned op)
    intro x u
    exact (run.grants x (.inl (h.constant op x u))).2 (r.readable op x (h.pool op ▸ u))
  · apply double_read_window ov (by rw [h.one];exact s.res.placed.poolAligned)
    intro x u
    exact (run.grants x (.inl (oneHit x u))).2 (s.res.pool x (h.one ▸ u))
  · change (t.cpu.reg 2#5).toNat % 16 = 0
    rw [h.active.stack];exact s.low_aligned
  · change (t.cpu.reg 1#5).toNat % 2 = 0
    rw [h.link]
    have := s.res.aligned
    bv_omega
  · rw [words_of_same_cells _ ov (by change 48 ≤ 48;decide) (fun x u => run.static x (oneHit x u)),h.one]
    exact s.res.one
  · intro op
    rw [words_of_same_cells _ (valid op) (by cases op <;> exact of_decide_eq_true rfl) (pool op),h.pool]
    exact r.modulus op
  · rw [word_of_same_cells _ (valid .mul) 48 (of_decide_eq_true rfl) (pool .mul),h.pool]
    exact r.inverse

end Crypto.BlsAggregateKeys.RISCV64
