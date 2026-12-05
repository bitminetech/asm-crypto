import Proofs.KzgFrInverse.RISCVBody

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)

attribute [local irreducible] bodyOutput
def outputSetup : List Op :=
  [scalar (.add 29#5 0#5 2#5) 2, scalar (.add 30#5 0#5 9#5) 2, copyCounter]

def outputCursors (s : CPU) := run outputSetup (bodyOutput s)
def copiedOutput (s : CPU) := copyIterations 4 (outputCursors s)
def outputEvents (s : CPU) : List (List Access) :=
  observations outputSetup (bodyOutput s) ++ copyEvents 4 (outputCursors s)

theorem output_setup_checked : checkFragment .power 0xb2 outputSetup = true := by decide +kernel

theorem output_cursors_effect (s : CPU) :
    let out := run outputSetup s
    out.pc = s.pc + 6#64 ∧ out.reg 29#5 = s.reg 2#5 ∧ out.reg 30#5 = s.reg 9#5 ∧
      out.reg 7#5 = 4#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [outputSetup, copyCounter, run, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

private theorem output_source {base : Addr} (c : Invocation base) :
    originalAccumulator c.cpu = ⟨(bodyOutput c.cpu).reg 2#5, 32⟩ := by
  rw [accumulator_range c, power_frame_sp c.pc, c.body.stack]

theorem Invocation.copy_out {base : Addr} (c : Invocation base) :
    LinkedReplay base (bodyOutput c.cpu) (outputEvents c.cpu) (copiedOutput c.cpu) := by
  let s := bodyOutput c.cpu
  let u := outputCursors c.cpu
  have body := c.body
  have pure : DataGrants outputSetup s := ⟨rfl, rfl, rfl, trivial⟩
  have path := fragment_replay output_setup_checked body.pc body.resources.code body.resources.powerExec pure
  obtain ⟨pc, source, dest, count, _, _⟩ := output_cursors_effect s
  have start : u.pc = powerBase base + BitVec.ofNat 64 CopySite.output.offset := by
    rw [show u.pc = _ from pc, body.pc, BitVec.add_assoc]
    rfl
  have readonly (i : Nat) (fits : i < 4) :
      (Access.read (u.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted u.mem = true := by
    have addr : u.reg 29#5 = (originalAccumulator c.cpu).base := source.trans (congrArg Region.base (output_source c)).symm
    have align : (originalAccumulator c.cpu).base.toNat % 8 = 0 := by
      rw [accumulator_range c]
      exact c.local_stack_aligned
    have allowed := read_access c.cpu.mem _ c.acc_valid align (fun p h => c.stackRead p (c.acc_inside p h))
      (8 * i) (by omega) (by change 8 * i + 8 ≤ 32; omega)
    rw [addr]
    exact ((c.initialize.append body.trace).append path).keeps_access _ allowed
  have writeable (i : Nat) (fits : i < 4) :
      (Access.write (u.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted u.mem = true := by
    have addr : u.reg 30#5 = (resultArea c.cpu).base := dest.trans body.destination
    have allowed := write_access c.cpu.mem _ c.resultExtent c.resultAligned c.resultWrite
      (8 * i) (by omega) (by change 8 * i + 8 ≤ 32; omega)
    rw [addr]
    exact ((c.initialize.append body.trace).append path).keeps_access _ allowed
  exact path.append (CopySite.output.iterations start count (by decide) (path.keeps_code body.resources.code)
    (path.keeps_exec body.resources.powerExec) readonly writeable)

theorem Invocation.output_copied {base : Addr} (c : Invocation base) :
    (copiedOutput c.cpu).mem = writeWords (bodyOutput c.cpu).mem (resultArea c.cpu).base
      (fun i => (bodyOutput c.cpu).mem.read64 ((originalAccumulator c.cpu).base + BitVec.ofNat 64 (8 * i))) 4 := by
  let s := bodyOutput c.cpu
  let u := outputCursors c.cpu
  obtain ⟨_, src, dst, _, _, mem⟩ := output_cursors_effect s
  have source : u.reg 29#5 = (originalAccumulator c.cpu).base :=
    src.trans (congrArg Region.base (output_source c)).symm
  have goal : u.reg 30#5 = (resultArea c.cpu).base := dst.trans c.body.destination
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
    (copiedOutput c.cpu).pc = powerBase base + 0xca#64 ∧
      (copiedOutput c.cpu).reg 2#5 = (bodyOutput c.cpu).reg 2#5 := by
  let s := bodyOutput c.cpu
  let u := outputCursors c.cpu
  obtain ⟨pc, _, _, count, sp, _⟩ := output_cursors_effect s
  have arrived := (copy_iterations_reach (n := 4) u (by decide) (by decide) count).1
  have same : u.pc = s.pc + 6#64 := pc
  have position : (copiedOutput c.cpu).pc = powerBase base + 0xca#64 := by
    change (copyIterations 4 u).pc = _
    rw [arrived, same, show s.pc = _ from c.body.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  exact ⟨position, (copy_iterations_keep 4 u 2#5 (by decide) (by decide) (by decide) (by decide)).trans sp⟩

end Crypto.Kzg.FrInverse.RISCV64
