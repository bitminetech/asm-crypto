import Proofs.BlsFp12CyclotomicPow.RISCVChildContext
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

theorem copyBackArgs_effect (s : CPU) :
    execute copyBackArgs s = (((((s.advance 2).put 29#5 (s.reg 2#5)).advance 2).put 30#5 (s.reg 9#5)).advance 4).put 7#5 72#64 := by
  simp (config := {decide := true}) [copyBackArgs, execute, scalar_step, Instruction.step, reg_put,
    reg_advance, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

theorem copyBackArgs_check : checkFragment 0xac copyBackArgs = true := by decide +kernel

structure BackResult (start s out : CPU) : Prop where
  state : Running start out
  pc : out.pc = start.pc + 0xc6#64
  count : out.reg 20#5 = s.reg 20#5
  value : values out.mem (resultRegion start).base = values s.mem (scratch start).base

theorem copy_back {base : Addr} (c : Invocation base) (s : CPU) (ready : Running c.cpu s)
    (pc : s.pc = c.cpu.pc + 0xac#64) :
    ∃ out, Path c.cpu s (observations copyBackArgs s ++ loopObservations copyCycle 72 (execute copyBackArgs s)) out ∧ BackResult c.cpu s out := by
  let mid := execute copyBackArgs s
  have first := copyBackArgs_effect s
  have p0 := fragment_observations copyBackArgs_check pc (ready.context.placed c) ⟨rfl, rfl, rfl, trivial⟩
  have src : mid.reg 29#5 = (scratch c.cpu).base := by
    change (execute copyBackArgs s).reg 29#5 = _
    rw [first]
    simpa (config := {decide := true}) [reg_put, reg_advance] using ready.pointers.sp
  have dst : mid.reg 30#5 = (resultRegion c.cpu).base := by
    change (execute copyBackArgs s).reg 30#5 = _
    rw [first]
    simpa (config := {decide := true}) [reg_put, reg_advance] using ready.pointers.dst
  have count : mid.reg 7 = BitVec.ofNat 64 72 := by
    change (execute copyBackArgs s).reg 7#5 = _
    rw [first]
    simp (config := {decide := true}) [reg_put]
  have atLoop : mid.pc = c.cpu.pc + BitVec.ofNat 64 (0xb4) := by
    change (execute copyBackArgs s).pc = _
    rw [first]
    simp [CPU.advance, CPU.put, pc, BitVec.add_assoc]
  have memory : mid.mem = s.mem := by change (execute copyBackArgs s).mem = _; rw [first]; rfl
  have midContext := ready.context.of_mem_eq memory
  have srcR : copiedRegion (mid.reg 29) 72 = scratch c.cpu := by
    change (⟨mid.reg 29#5, 576⟩ : Region) = _
    rw [src]
    rfl
  have dstR : copiedRegion (mid.reg 30) 72 = resultRegion c.cpu := by
    change (⟨mid.reg 30#5, 576⟩ : Region) = _
    rw [dst]
    rfl
  have read : ReadWindow (copiedRegion (mid.reg 29) 72) mid.mem := by
    rw [srcR]
    intro off aligned fits
    change off + 8 ≤ 576 at fits
    have gr := midContext.grants _ (c.readStack (3104 + off) (by omega) (by change 3104 + off + 8 ≤ 3728; omega))
    rw [show (scratch c.cpu).base = (stack c.cpu).base + BitVec.ofNat 64 3104 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact gr
  have write : WriteWindow (copiedRegion (mid.reg 30) 72) mid.mem := by
    rw [dstR]
    exact fun off aligned fits => midContext.grants _ (c.writeResult off aligned fits)
  have apart : (copiedRegion (mid.reg 30) 72).Disjoint (copiedRegion (mid.reg 29) 72) := by
    rw [dstR, srcR]
    exact fun p h => c.stackResult p ⟨scratch_inside c p h.2,h.1⟩
  have run := copy_replay _ (show checkFragment 0xb4 copyCycle = true by decide +kernel) (midContext.placed c) atLoop 72 (by decide) count
    (dstR.symm ▸ c.resultValid) (srcR.symm ▸ (scratch_window c).1) apart read write 72 (by decide)
  obtain ⟨copied, done⟩ := copy_prefix mid 72 (by decide) (dstR.symm ▸ c.resultValid) (srcR.symm ▸ (scratch_window c).1)
    apart count 72 (by decide)
  let out := loop copyCycle 72 mid
  have mem : out.mem = copyWords s.mem (resultRegion c.cpu).base (scratch c.cpu).base 72 := by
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
    change (execute copyBackArgs s).reg r = _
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
  have val : values out.mem (resultRegion c.cpu).base = values s.mem (scratch c.cpu).base := by
    rw [mem]
    unfold values
    have low := seeded_fp6 s.mem (resultRegion c.cpu).base (scratch c.cpu).base 0 (by decide)
    have high := seeded_fp6 s.mem (resultRegion c.cpu).base (scratch c.cpu).base 36 (by decide)
    have low' : BlsFp6Neg.readFp6 (copyWords s.mem (resultRegion c.cpu).base (scratch c.cpu).base 72) (resultRegion c.cpu).base = BlsFp6Neg.readFp6 s.mem (scratch c.cpu).base :=
      by simpa using low
    rw [low', show BlsFp6Neg.readFp6 (copyWords s.mem (resultRegion c.cpu).base (scratch c.cpu).base 72) ((resultRegion c.cpu).base + 288#64) =
      BlsFp6Neg.readFp6 s.mem ((scratch c.cpu).base + 288#64) from high]
  refine ⟨out, p0.append copyPath, ⟨⟨ctx, ptr⟩, ?_, finalReg 20#5 (by decide) (by decide) (by decide) (by decide), val⟩⟩
  · change out.pc = _ at done
    rw [done, atLoop]
    simp [BitVec.add_assoc]

def jumpOff (z : Bool) := if z then 0x5a else 0xaa
def jumpDest (z : Bool) := if z then 0xcc else 0xc6
def jumpOps (z : Bool) := [scalar (.jump (if z then 114#64 else 28#64)) 2]
def jumpTrace (pc : Addr) (z : Bool) := [[Crypto.RISCV64.Access.fetch (pc + BitVec.ofNat 64 (jumpOff z)) 2]]

theorem jump_run {base : Addr} (c : Invocation base) (s : CPU) (z : Bool) (ctx : Context c.cpu s)
    (pc : s.pc = c.cpu.pc + BitVec.ofNat 64 (jumpOff z)) :
    Path c.cpu s (jumpTrace c.cpu.pc z)
      {s with pc := c.cpu.pc + BitVec.ofNat 64 (jumpDest z)} := by
  have check : checkFragment (jumpOff z) (jumpOps z) = true := by cases z <;> decide +kernel
  have run := fragment_observations check pc (ctx.placed c) (by cases z <;> exact ⟨rfl,trivial⟩)
  have seen : observations (jumpOps z) s = [[Crypto.RISCV64.Access.fetch s.pc 2]] := by cases z <;> rfl
  have eff : execute (jumpOps z) s = {s with pc := c.cpu.pc + BitVec.ofNat 64 (jumpDest z)} := by
    cases z <;> simp [jumpOps,execute,scalar_step,Instruction.step,pc,BitVec.add_assoc,jumpDest,jumpOff]
  rw [seen,pc,eff] at run
  exact run

end Crypto.BlsFp12CyclotomicPow.RISCV64
