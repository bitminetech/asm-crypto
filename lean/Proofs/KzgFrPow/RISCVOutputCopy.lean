import Proofs.KzgFrPow.RISCVOutputPath
import Proofs.KzgFrPow.RISCVBody

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse.RISCV64 (copyIterations copy_iterations_reach copy_iterations_keep copy_at_addresses)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)

attribute [local irreducible] afterBody
def callerOutput (s : CPU) := copiedOutput (afterBody s)
def callerOutputEvents (s : CPU) := outputEvents (afterBody s)

theorem output_source {base : Addr} (c : Invocation base) :
    originalAccumulator c.cpu = ⟨(afterBody c.cpu).reg 2#5, 32⟩ := by
  change originalAccumulator c.cpu = ⟨(afterBody c.cpu).reg 2#5, (originalAccumulator c.cpu).bytes⟩
  rw [c.body.stack, c.scan_registers.2.2.1, accumulator_range c]

theorem Invocation.copy_out {base : Addr} (c : Invocation base) :
    LinkedReplay base (afterBody c.cpu) (callerOutputEvents c.cpu) (callerOutput c.cpu) := by
  let s := afterBody c.cpu
  have ran := c.initialize.append c.body.trace
  have read (i : Fin 4) : (Access.read (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true := by
    have align : (originalAccumulator c.cpu).base.toNat % 8 = 0 := by
      rw [accumulator_range c]; exact c.local_stack_aligned
    rw [show s.reg 2#5 = _ from (congrArg Region.base (output_source c)).symm]
    exact ran.keeps_access _ (read_access c.cpu.mem _ c.acc_valid align (fun p h => c.stackRead p (c.acc_inside p h))
      (8 * i.val) (by omega) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega))
  have write (i : Fin 4) : (Access.write (s.reg 9#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true := by
    have target : s.reg 9#5 = (resultArea c.cpu).base :=
      c.body.destination.trans (c.scan_registers.2.2.2.1.trans (power_frame_reg c.cpu 12#5 (by decide)))
    rw [target]
    exact ran.keeps_access _ (write_access c.cpu.mem _ c.resultExtent c.resultAligned c.resultWrite
      (8 * i.val) (by omega) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega))
  exact (output_path c.body.pc c.body.resources.code c.body.resources.powerExec read write).1

theorem Invocation.output_copied {base : Addr} (c : Invocation base) :
    (callerOutput c.cpu).mem = writeWords (afterBody c.cpu).mem (resultArea c.cpu).base
      (fun i => (afterBody c.cpu).mem.read64 ((originalAccumulator c.cpu).base + BitVec.ofNat 64 (8 * i))) 4 := by
  let s := afterBody c.cpu
  let u := outputCursors (afterBody c.cpu)
  obtain ⟨_, src, dst, _, _, mem⟩ := output_cursors_effect s
  have source : u.reg 29#5 = (originalAccumulator c.cpu).base :=
    src.trans (congrArg Region.base (output_source c)).symm
  have goal : u.reg 30#5 = (resultArea c.cpu).base := dst.trans (c.body.destination.trans (c.scan_registers.2.2.2.1.trans (power_frame_reg c.cpu 12#5 (by decide))))
  have memory : u.mem = s.mem := mem
  have apart : (originalAccumulator c.cpu).Disjoint (resultArea c.cpu) := fun p h =>
    c.stackResult p ⟨c.acc_inside p h.1, h.2⟩
  have original : (Crypto.BlsG1Neg.copyRegion (u.reg 29#5) 4).Valid := source.symm ▸ c.acc_valid
  have result : (Crypto.BlsG1Neg.copyRegion (u.reg 30#5) 4).Valid := goal.symm ▸ c.resultExtent
  have disjoint : (Crypto.BlsG1Neg.copyRegion (u.reg 29#5) 4).Disjoint (Crypto.BlsG1Neg.copyRegion (u.reg 30#5) 4) :=
    source.symm ▸ goal.symm ▸ apart
  have copy := copy_at_addresses 4 u original result disjoint
  rw [source, goal, memory] at copy
  exact copy

theorem Invocation.output_pointer {base : Addr} (c : Invocation base) :
    (callerOutput c.cpu).pc = base + 0xe6#64 ∧
      (callerOutput c.cpu).reg 2#5 = (afterBody c.cpu).reg 2#5 := by
  let s := afterBody c.cpu
  let u := outputCursors (afterBody c.cpu)
  obtain ⟨pc, _, _, count, sp, _⟩ := output_cursors_effect s
  have arrived := (copy_iterations_reach (n := 4) u (by decide) (by decide) count).1
  have same : u.pc = s.pc + 6#64 := pc
  have position : (callerOutput c.cpu).pc = base + 0xe6#64 := by
    change (copyIterations 4 u).pc = _
    rw [arrived, same, show s.pc = _ from c.body.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  exact ⟨position, (copy_iterations_keep 4 u 2#5 (by decide) (by decide) (by decide) (by decide)).trans sp⟩

end Crypto.Kzg.FrPow.RISCV64
