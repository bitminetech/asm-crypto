import Proofs.BlsFp12CyclotomicPow.RISCVPositiveSeed
import Proofs.BlsFp12CyclotomicPow.RISCVSeekReplay
import Proofs.BlsFp12CyclotomicPow.RISCVRounds

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg Instruction reg_put reg_advance)
open Crypto.BlsFp12Mul (values fromFp12)

def topEvents (s : CPU) : List (List Access) :=
  [[Access.fetch (s.pc + 0x96#64) 4]] ++ (seekEvents s.pc (topBit (exponent s)) 63 ++
    [[Access.fetch (s.pc + 0xa6#64) 2], [Access.fetch (s.pc + 0xa8#64) 4]])

theorem run_top {base : Addr} (c : Invocation base) (s : CPU) (seed : PositiveResult c.cpu s)
    (nonzero : exponent c.cpu ≠ 0#64) :
    ∃ out, Path c.cpu s (topEvents c.cpu) out ∧
      (topBit (exponent c.cpu) = 0 → LoopDone c.cpu out) ∧
      (∀ j, topBit (exponent c.cpu) = j + 1 → LoopHead c.cpu out j) := by
  let first := execute seekArgs s
  have effect : first = (s.advance 4).put 20#5 63#64 := by
    simp [first, seekArgs, execute, scalar_step, Instruction.step, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  have initial := fragment_observations seek_checks.1 seed.pc (seed.state.context.placed c) ⟨rfl, trivial⟩
  have firstMem : first.mem = s.mem := by rw [effect]; rfl
  have firstPC : first.pc = c.cpu.pc + 0x9a#64 := by
    rw [effect]
    change s.pc + 4#64 = _
    rw [seed.pc, BitVec.add_assoc]
    rfl
  have kept (r : Reg) (distinct : r ≠ 20#5) : first.reg r = s.reg r := by
    rw [effect]
    by_cases zero : r = 0#5 <;> simp [zero, reg_put, reg_advance, distinct, Crypto.RISCV64.reg_zero] <;> exact (Crypto.RISCV64.reg_zero _).symm
  have firstIdx : first.reg 20#5 = 63#64 := by
    rw [effect]
    simp (config := {decide := true}) [reg_put]
  have firstReady : Running c.cpu first :=
    ⟨seed.state.context.of_mem_eq firstMem, ⟨(kept _ (by decide)).trans seed.state.pointers.dst,
      (kept _ (by decide)).trans seed.state.pointers.src, (kept _ (by decide)).trans seed.state.pointers.exponent,
      (kept _ (by decide)).trans seed.state.pointers.sp⟩⟩
  have fits := top_in_word (exponent c.cpu) nonzero
  obtain ⟨top, seekPath, seekReady, seekMem, seekPC, seekIndex⟩ :=
    seek_from_linked c first firstReady firstPC 63 (by decide) firstIdx (by omega) nonzero
  let i : Fin 64 := ⟨topBit (exponent c.cpu), fits⟩
  obtain ⟨latchPath, ready, mem, count, pc⟩ := latch_run c top seekReady true seekPC i seekIndex
  let next := execute (loopLatch true) top
  have seeded : values next.mem (resultRegion c.cpu).base = fromFp12 (baseValue c.cpu) := by
    rw [mem, seekMem, firstMem]
    exact seed.value
  have topPrefix := prefix_top (exponent c.cpu) nonzero
  have initObs : observations seekArgs s = [[Access.fetch (c.cpu.pc + 0x96#64) 4]] := by
    change [[Access.fetch s.pc 4]] = _
    rw [seed.pc]
  have topObs : observations (loopLatch true) top =
      [[Access.fetch (c.cpu.pc + 0xa6#64) 2], [Access.fetch (c.cpu.pc + 0xa8#64) 4]] := by
    change [[Access.fetch top.pc 2], [Access.fetch (top.pc + 2#64) 4]] = _
    rw [seekPC, BitVec.add_assoc]
    rfl
  rw [initObs] at initial
  rw [topObs] at latchPath
  refine ⟨next, initial.append (seekPath.append latchPath), ?_, ?_⟩
  · intro zero
    rw [zero, prefix_zero] at topPrefix
    exact ⟨ready, by simpa [latchTarget, i, zero] using pc, by rw [topPrefix, pow_one]; exact seeded⟩
  · intro j span
    have nz : topBit (exponent c.cpu) ≠ 0 := by omega
    have index : next.reg 20#5 = BitVec.ofNat 64 j := by
      rw [count, show i.val = j + 1 from span, BitVec.ofNat_add]
      bv_omega
    have high : highBits (exponent c.cpu) (j + 1) = 1 := by rw [← span]; exact topPrefix
    exact ⟨ready, by simpa [latchTarget, i, nz] using pc, index, by rw [high, pow_one]; exact seeded⟩

theorem from_top {base : Addr} (c : Invocation base) (s : CPU) (seed : PositiveResult c.cpu s)
    (nonzero : exponent c.cpu ≠ 0#64) :
    ∃ out events, Path c.cpu s events out ∧ LoopDone c.cpu out := by
  obtain ⟨next, run, ended, begins⟩ := run_top c s seed nonzero
  have fits := top_in_word (exponent c.cpu) nonzero
  cases h : topBit (exponent c.cpu) with
  | zero => exact ⟨next, _, run, ended h⟩
  | succ j =>
    obtain ⟨out, _, body, done⟩ := finish_low_bits c next j (by omega) (begins j h)
    exact ⟨out, _, run.append body, done⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
