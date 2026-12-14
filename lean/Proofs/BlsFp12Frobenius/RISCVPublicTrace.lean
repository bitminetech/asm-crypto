import Proofs.BlsFp12Frobenius.RISCVPublicLocal

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

private theorem copy_controls {base : Addr} (c : Invocation base) {s : CPU} (i : Fin 6)
    (located : Addressed base c.cpu s (indexed s) i) :
    (copyBegin s).pc = base + 74#64 ∧ (copyDone s).pc = base + 92#64 ∧ (negationArgs s).pc = base + 98#64 ∧
    source (copyBegin s) = laneAddr (input c.cpu) i ∧ target (copyBegin s) = scratch c.cpu ∧
    (copyBegin s).reg 7#5 = 6#64 := by
  have setup := copy_setup i located
  let geo := copy_layout c i
  have first := setup.2.2.1
  have second := setup.2.2.2.1
  have copies := copy_prefix_effect (copyBegin s) setup.2.2.2.2.1 (second.symm ▸ geo.dst) (first.symm ▸ geo.src)
    (.inr (first.symm ▸ second.symm ▸ geo.separate)) 6 (by decide)
  have endPC : (copyDone s).pc = base + 92#64 := by
    change (runCopy (copyBegin s) 6).pc = _
    have copyPC : (copyBegin s).pc = base + 74#64 := setup.1
    rw [copies.pc, if_pos rfl, copyPC, BitVec.add_assoc]
    rfl
  have argPC : (negationArgs s).pc = base + 98#64 := by
    unfold negationArgs
    rw [linear_run _ _ (by decide +kernel), endPC, BitVec.add_assoc]
    rfl
  exact ⟨setup.1, endPC, argPC, first, second, setup.2.2.2.2.1⟩

set_option maxRecDepth 19000 in
set_option maxHeartbeats 6500000 in
theorem prepare_public {base : Addr} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {s t : CPU} (i : Fin 6) (a : ReadyLane base c.cpu s i) (b : ReadyLane base d.cpu t i)
    {events other : List (List Observation)} (one : PrepareTrace c s i events) (two : PrepareTrace d t i other) :
    events = other := by
  obtain ⟨negA, locatedA, rfl⟩ := one
  obtain ⟨negB, locatedB, rfl⟩ := two
  have equalNeg : Crypto.BlsPsi.RISCV64.Neg.SamePublic (negationCall s) (negationCall t) := by
    refine ⟨negA.pc.trans negB.pc.symm, ?_, ?_, negA.link.trans negB.link.symm, ?_⟩
    · rw [negA.src, negB.src, same.input]
    · rw [negA.dst, negB.dst, same.temp]
    · rw [negA.pointers.work, negB.pointers.work, same.temp]
  have child : negTrace (negationCall s) = negTrace (negationCall t) :=
    Crypto.BlsFpNeg.RISCV64.Standard.Actual.entry_public equalNeg
  have f := copy_controls c i locatedA
  have g := copy_controls d i locatedB
  rw [index_observed i a.pointers a.pc, index_observed i b.pointers b.pc,
    (pure_fragments (indexed s)).1, (pure_fragments (indexed t)).1, locatedA.pc, locatedB.pc,
    copied_observed c i f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2 6 (by decide),
    copied_observed d i g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2 6 (by decide),
    f.1, g.1, f.2.2.2.1, g.2.2.2.1, f.2.2.2.2.1, g.2.2.2.2.1,
    same.temp, same.input, (pure_fragments (copyDone s)).2.1, (pure_fragments (copyDone t)).2.1, f.2.1, g.2.1,
    (pure_fragments (negationArgs s)).2.2.1, (pure_fragments (negationArgs t)).2.2.1, f.2.2.1, g.2.2.1, child]

set_option maxRecDepth 19000 in
set_option maxHeartbeats 6500000 in
theorem product_public {base : Addr} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {beforeA beforeB s t : CPU} (i : Fin 6) (a : ScratchLane base c.cpu beforeA s i) (b : ScratchLane base d.cpu beforeB t i)
    {events other : List (List Observation)} (one : ProductTrace c s i events) (two : ProductTrace d t i other) :
    events = other := by
  obtain ⟨argA, innerA, regsA, pcA, rfl⟩ := one
  obtain ⟨argB, innerB, regsB, pcB, rfl⟩ := two
  have regA (r : Crypto.RISCV64.Reg) : innerA.cpu.reg r = (multiplyCall s).reg r := by simp only [Crypto.RISCV64.CPU.reg, regsA]
  have regB (r : Crypto.RISCV64.Reg) : innerB.cpu.reg r = (multiplyCall t).reg r := by simp only [Crypto.RISCV64.CPU.reg, regsB]
  have equalMul : BlsFp2MulStandard.RISCV64.SamePublic innerA.cpu innerB.cpu := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pcA, pcB, argA.pc, argB.pc]
    · change innerA.cpu.reg 2#5 = innerB.cpu.reg 2#5
      rw [regA, regB, argA.sp, argB.sp, same.temp]
    · change innerA.cpu.reg 12#5 = innerB.cpu.reg 12#5
      rw [regA, regB, argA.dst, argB.dst, same.output]
    · change innerA.cpu.reg 10#5 = innerB.cpu.reg 10#5
      rw [regA, regB, argA.temp, argB.temp, same.temp]
    · change innerA.cpu.reg 11#5 = innerB.cpu.reg 11#5
      rw [regA, regB, argA.factor, argB.factor]
    · change innerA.cpu.reg 1#5 = innerB.cpu.reg 1#5
      rw [regA, regB, argA.link, argB.link]
  have child := BlsFp2MulStandard.RISCV64.public_trace innerA innerB equalMul
  have args (p : CPU) (pc : p.pc = base + 102#64) : (multiplyArgs p).pc = base + 118#64 := by
    unfold multiplyArgs
    rw [linear_run _ _ (by decide +kernel), pc, BitVec.add_assoc]
    rfl
  rw [(pure_fragments s).2.2.2.1, (pure_fragments t).2.2.2.1, a.pc, b.pc,
    (pure_fragments (multiplyArgs s)).2.2.2.2.1, (pure_fragments (multiplyArgs t)).2.2.2.2.1,
    args s a.pc, args t b.pc, child]

set_option maxRecDepth 17000 in
theorem loop_public {base : Addr} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {n : Nat} {s t : CPU} {events other : List (List Observation)}
    (a : LoopTrace c n s events) (b : LoopTrace d n t other) : events = other := by
  induction a generalizing t other with
  | captured =>
    cases b
    rw [observed_capture, observed_capture, c.pc, d.pc, same.stack]
  | @iteration i start temp result prior prepare multiply fits early ready prep scratchFacts mul done ih =>
    cases b with
    | @iteration j otherStart otherTemp otherResult altPrior altPrep altMul altFits altEarly altReady altPrepare
        altScratch altProduct altDone =>
      have history := ih altEarly
      have preparation := prepare_public c d same ⟨i, fits⟩ ready altReady prep altPrepare
      have applied := product_public c d same ⟨i, fits⟩ scratchFacts altScratch mul altProduct
      rw [history, preparation, applied, (pure_fragments result).2.2.2.2.2, (pure_fragments otherResult).2.2.2.2.2,
        done.pc, altDone.pc]

theorem transcript_public {base : Addr} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {events other : List (List Observation)} (a : Transcript c events) (b : Transcript d other) : events = other := by
  obtain ⟨s, prefixA, stateA, loopA, rfl⟩ := a
  obtain ⟨t, prefixB, stateB, loopB, rfl⟩ := b
  rw [loop_public c d same loopA loopB, observed_leave, observed_leave, stateA.pc,
    stateB.pc, stateA.pointers.work, stateB.pointers.work, same.temp]

end Crypto.BlsFp12Frobenius.RISCV64
