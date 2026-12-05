import Proofs.BlsFp12CyclotomicPow.X86Rounds
import Proofs.BlsFp12CyclotomicPow.X86PositiveReplay

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Mul (values fromFp12)

def topEvents (s : Cpu) : List Event :=
  [(s.rip + 0x632#64, scanTop, []),
   (s.rip + BitVec.ofNat 64 (latchOffset true), decrement, []),
   (s.rip + BitVec.ofNat 64 (latchOffset true + 4), latchInstruction true, [])]

theorem run_top {base : Val} (c : Invocation base) (s : Cpu) (seed : PositiveResult c.cpu s)
    (nonzero : exponent c.cpu ≠ 0#64) :
    ∃ out, Path c.cpu c.authority s (topEvents c.cpu) out ∧
      (topBit (exponent c.cpu) = 0 → LoopDone c.cpu out) ∧
      (∀ j, topBit (exponent c.cpu) = j + 1 → LoopHead c.cpu out j) := by
  let scanned := step scanTop s
  let i : Fin 64 := ⟨topBit (exponent c.cpu), top_in_word _ nonzero⟩
  have notZero : s.regs.get .r12 ≠ 0#64 := by rw [seed.state.pointers.word]; exact nonzero
  obtain ⟨regs, pc, memory, live⟩ := scan_effect s seed.state.live notZero
  have stepPath := step_at (seed.state.context.placed c) seed.state.live seed.pc (by decide)
    (by decide +kernel) linked_sites.2.1 (.scan rfl) (show observed s scanTop = some [] from rfl) (by simp)
  have scanPath : Path c.cpu c.authority s [(s.rip, scanTop, [])] scanned := by
    simpa using Path.wrapper stepPath (.nil _)
  have ptr (id : GPR) (other : id ≠ .r13) : scanned.regs.get id = s.regs.get id := by
    change (step scanTop s).regs.get id = _
    rw [show (step scanTop s).regs = _ from regs]
    simp [Regs.get_set_ne, other, Ne.symm other]
  have ready : Running c.cpu scanned :=
    ⟨seed.state.context.of_mem_eq memory, live, ⟨(ptr .rbx (by decide)).trans seed.state.pointers.output,
      (ptr .rbp (by decide)).trans seed.state.pointers.operand, (ptr .r12 (by decide)).trans seed.state.pointers.word,
      (ptr .rsp (by decide)).trans seed.state.pointers.stack⟩⟩
  have atLatch : scanned.rip = c.cpu.rip + BitVec.ofNat 64 (latchOffset true) := by
    change (step scanTop s).rip = _
    rw [show (step scanTop s).rip = s.rip + 4#64 from pc, seed.pc, BitVec.add_assoc]
    rfl
  have idx : scanned.regs.get .r13 = BitVec.ofNat 64 i.val := by
    change (step scanTop s).regs.get .r13 = _
    rw [show (step scanTop s).regs = _ from regs]
    simp [Regs.get_set_same, seed.state.pointers.word, i]
  obtain ⟨start, test⟩ := latch_run c scanned i true ready atLatch idx
  let next := Crypto.ChaCha20.X86_64.execute (latchCode true) scanned
  have seedValue : values (byteView next.mem) (resultRegion c.cpu).base = fromFp12 (baseValue c.cpu) := by
    rw [test.memory, show scanned.mem = s.mem from memory]
    exact seed.value
  refine ⟨next, ?_, ?_, ?_⟩
  · simpa [topEvents, seed.pc] using scanPath.append start
  · intro zero
    have endPower := prefix_top (exponent c.cpu) nonzero
    rw [zero, prefix_zero] at endPower
    exact ⟨test.state, by simpa [exitOrLoop, i, zero] using test.pc, by rw [endPower, pow_one]; exact seedValue⟩
  · intro j span
    have nz : topBit (exponent c.cpu) ≠ 0 := by omega
    have word : next.regs.get .r13 = BitVec.ofNat 64 j := by
      rw [test.counter, show i.val = j + 1 from span, BitVec.ofNat_add]
      bv_omega
    have prefixValue : highBits (exponent c.cpu) (j + 1) = 1 := by
      rw [← span]
      exact prefix_top (exponent c.cpu) nonzero
    exact ⟨test.state, by simpa [exitOrLoop, i, nz] using test.pc, word,
      by rw [prefixValue, pow_one]; exact seedValue⟩

theorem from_top {base : Val} (c : Invocation base) (s : Cpu) (seed : PositiveResult c.cpu s)
    (nonzero : exponent c.cpu ≠ 0#64) :
    ∃ out events, Path c.cpu c.authority s events out ∧ LoopDone c.cpu out := by
  obtain ⟨next, run, ended, begins⟩ := run_top c s seed nonzero
  have fits := top_in_word (exponent c.cpu) nonzero
  cases h : topBit (exponent c.cpu) with
  | zero => exact ⟨next, _, run, ended h⟩
  | succ j =>
    obtain ⟨out, _, body, done⟩ := finish_low_bits c next j (by omega) (begins j h)
    exact ⟨out, _, run.append body, done⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
