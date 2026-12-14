import Proofs.BlsFp12CyclotomicPow.RISCVSeedReplay
import Proofs.BlsFp12CyclotomicPow.RISCVRunning
import Proofs.BlsFp12CyclotomicPow.ARMSeedMemory

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction reg_put reg_advance)
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (seeded_fp6 canonical_values)

theorem positiveArgs_effect (s : CPU) :
    execute positiveArgs s = (((((s.advance 2).put 29#5 (s.reg 18#5)).advance 2).put 30#5 (s.reg 9#5)).advance 4).put 7#5 72#64 := by
  simp (config := {decide := true}) [positiveArgs, execute, scalar_step, Instruction.step, reg_put,
    reg_advance, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

theorem positiveArgs_check : checkFragment 0x5c positiveArgs = true := by decide +kernel

structure PositiveResult (start out : CPU) : Prop where
  state : Running start out
  pc : out.pc = start.pc + 0x76#64
  value : values out.mem (resultRegion start).base = fromFp12 (baseValue start)

theorem positive_seed {base : Addr} (c : Invocation base) (s : CPU) (ready : Running c.cpu s)
    (pc : s.pc = c.cpu.pc + 0x5c#64) :
    ∃ out, Path c.cpu s (observations positiveArgs s ++ loopObservations copyCycle 72 (execute positiveArgs s)) out ∧ PositiveResult c.cpu out := by
  let mid := execute positiveArgs s
  have first := positiveArgs_effect s
  have p0 := fragment_observations positiveArgs_check pc (ready.context.placed c) ⟨rfl, rfl, rfl, trivial⟩
  have src : mid.reg 29#5 = (baseRegion c.cpu).base := by
    change (execute positiveArgs s).reg 29#5 = _
    rw [first]
    simpa (config := {decide := true}) [reg_put, reg_advance] using ready.pointers.src
  have dst : mid.reg 30#5 = (resultRegion c.cpu).base := by
    change (execute positiveArgs s).reg 30#5 = _
    rw [first]
    simpa (config := {decide := true}) [reg_put, reg_advance] using ready.pointers.dst
  have count : mid.reg 7 = BitVec.ofNat 64 72 := by
    change (execute positiveArgs s).reg 7#5 = _
    rw [first]
    simp (config := {decide := true}) [reg_put]
  have atLoop : mid.pc = c.cpu.pc + BitVec.ofNat 64 (copySet false) := by
    change (execute positiveArgs s).pc = _
    rw [first]
    simp [copySet, CPU.advance, CPU.put, pc, BitVec.add_assoc]
  have memory : mid.mem = s.mem := by change (execute positiveArgs s).mem = _; rw [first]; rfl
  have midContext := ready.context.of_mem_eq memory
  have srcR : copiedRegion (mid.reg 29) 72 = baseRegion c.cpu := by
    change (⟨mid.reg 29#5, 576⟩ : Region) = _
    rw [src]
    rfl
  have dstR : copiedRegion (mid.reg 30) 72 = resultRegion c.cpu := by
    change (⟨mid.reg 30#5, 576⟩ : Region) = _
    rw [dst]
    rfl
  have read : ReadWindow (copiedRegion (mid.reg 29) 72) mid.mem := by
    rw [srcR]
    exact fun off aligned fits => midContext.grants _ (c.readBase off aligned fits)
  have write : WriteWindow (copiedRegion (mid.reg 30) 72) mid.mem := by
    rw [dstR]
    exact fun off aligned fits => midContext.grants _ (c.writeResult off aligned fits)
  have apart : (copiedRegion (mid.reg 30) 72).Disjoint (copiedRegion (mid.reg 29) 72) := by
    rw [dstR, srcR]
    exact c.resultBase
  have run := copy_replay _ (copy_checks false) (midContext.placed c) atLoop 72 (by decide) count
    (dstR.symm ▸ c.resultValid) (srcR.symm ▸ c.baseValid) apart read write 72 (by decide)
  obtain ⟨copied, done⟩ := copy_prefix mid 72 (by decide) (dstR.symm ▸ c.resultValid) (srcR.symm ▸ c.baseValid)
    apart count 72 (by decide)
  let out := loop copyCycle 72 mid
  have mem : out.mem = copyWords s.mem (resultRegion c.cpu).base (baseRegion c.cpu).base 72 := by
    have h := copied.memory
    change out.mem = copyWords mid.mem (mid.reg 30#5) (mid.reg 29#5) 72 at h
    rwa [memory, src, dst] at h
  have copyPath : Path c.cpu mid (loopObservations copyCycle 72 mid) out := by
    have loaded := midContext.placed c
    simpa using Path.wrapper loaded.loaded (loaded.execute .wrapper) run (.nil out)
  have stable (p : Addr) (away : ¬(resultRegion c.cpu).Contains p) : out.mem.cells p = mid.mem.cells p := by
    rw [mem, memory]
    have room : (copiedRegion (resultRegion c.cpu).base 72).Valid := c.resultValid
    exact copied_outside _ _ _ _ room _ away
  have ctx := midContext.keep copyPath (fun p _ h => stable p h)
    (fun p h => stable p (fun w => c.stackResult p ⟨savedArea_inside c p h, w⟩))
  have setupReg (r : Reg) (n1 : r ≠ 7#5) (n2 : r ≠ 29#5) (n3 : r ≠ 30#5) : mid.reg r = s.reg r := by
    change (execute positiveArgs s).reg r = _
    rw [first]
    simp only [reg_put, reg_advance, n1, n2, n3, if_false]
    split <;> simp_all <;> exact (Crypto.RISCV64.reg_zero _).symm
  have finalReg (r : Reg) (n1 : r ≠ 7#5) (n2 : r ≠ 28#5) (n3 : r ≠ 29#5) (n4 : r ≠ 30#5) : out.reg r = s.reg r :=
    (copy_loop_reg _ _ _ n1 n2 n3 n4).trans (setupReg _ n1 n3 n4)
  have ptr : Pointers c.cpu out :=
    ⟨(finalReg 9#5 (by decide) (by decide) (by decide) (by decide)).trans ready.pointers.dst,
     (finalReg 18#5 (by decide) (by decide) (by decide) (by decide)).trans ready.pointers.src,
     (finalReg 19#5 (by decide) (by decide) (by decide) (by decide)).trans ready.pointers.exponent,
     (finalReg 2#5 (by decide) (by decide) (by decide) (by decide)).trans ready.pointers.sp⟩
  have val : values out.mem (resultRegion c.cpu).base = values s.mem (baseRegion c.cpu).base := by
    rw [mem]
    unfold values
    have low := seeded_fp6 s.mem (resultRegion c.cpu).base (baseRegion c.cpu).base 0 (by decide)
    have high := seeded_fp6 s.mem (resultRegion c.cpu).base (baseRegion c.cpu).base 36 (by decide)
    have low' : BlsFp6Neg.readFp6 (copyWords s.mem (resultRegion c.cpu).base (baseRegion c.cpu).base 72) (resultRegion c.cpu).base = BlsFp6Neg.readFp6 s.mem (baseRegion c.cpu).base :=
      by simpa using low
    rw [low', show BlsFp6Neg.readFp6 (copyWords s.mem (resultRegion c.cpu).base (baseRegion c.cpu).base 72) ((resultRegion c.cpu).base + 288#64) =
      BlsFp6Neg.readFp6 s.mem ((baseRegion c.cpu).base + 288#64) from high]
  refine ⟨out, p0.append copyPath, ⟨⟨ctx, ptr⟩, ?_, ?_⟩⟩
  · change out.pc = _ at done
    rw [done, atLoop]
    simp [copySet, BitVec.add_assoc]
  · rw [val, canonical_values _ _ (ready.context.baseCanonical c), ready.context.baseValue c]
    rfl

end Crypto.BlsFp12CyclotomicPow.RISCV64
