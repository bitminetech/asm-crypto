import Proofs.Ed25519ScalarReduce.RISCVSumRun

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open Crypto.RISCV64 (CPU Addr Memory Instruction)
open Crypto.Poly1305.RISCV64 (Op execute scalar)

def beforeFinal (s : CPU) := execute finalArgs (afterSum s)
def finalEntry (s : CPU) := CallSite.standardProduct.op.step (beforeFinal s)

def oneMemory (s : CPU) : Memory :=
  let p := s.reg 2
  s.mem.write64 (p + 32#64) 1 |>.write64 (p + 40#64) 0
    |>.write64 (p + 48#64) 0 |>.write64 (p + 56#64) 0

structure FinalArguments (s out : CPU) : Prop where
  pc : out.pc = s.pc + 18#64
  stack : out.reg 2 = s.reg 2
  left : out.reg 10 = s.reg 2
  right : out.reg 11 = s.reg 2 + 32#64
  table : out.reg 12 = s.reg 9
  result : out.reg 13 = s.reg 8
  memory : out.mem = oneMemory s

private theorem final_arguments (s : CPU) : FinalArguments s (execute finalArgs s) := by
  constructor <;> simp (config := {decide := true}) [finalArgs, move, addr, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.write, CPU.advance, oneMemory, Crypto.RISCV64.Width.store, BitVec.add_assoc]

structure FinalInputs (base : Addr) (s : CPU) : Prop where
  pc : (finalEntry s).pc = base + mulDelta
  returnLink : (finalEntry s).reg 1 = base + 148#64
  stack : (finalEntry s).reg 2 = (localRegion s).base
  left : (finalEntry s).reg 10 = (localRegion s).base
  right : (finalEntry s).reg 11 = (localRegion s).base + 32#64
  table : (finalEntry s).reg 12 = (poolRegion base).base
  result : (finalEntry s).reg 13 = s.reg 11
  memory : (finalEntry s).mem = oneMemory (afterSum s)

attribute [local irreducible] afterSum

theorem SumRun.final_inputs {base : Addr} {call : Invocation base} (sum : SumRun base call.cpu) :
    FinalInputs base call.cpu := by
  let s := afterSum call.cpu
  let pre := beforeFinal call.cpu
  have args := final_arguments s
  have pc : pre.pc = base + BitVec.ofNat 64 CallSite.standardProduct.offset := by
    have here : pre.pc = s.pc + 18#64 := args.pc
    rw [here, sum.cursor]
    change base + 126#64 + 18#64 = base + 144#64
    bv_omega
  obtain ⟨target, _, memory, kept⟩ := CallSite.standardProduct.retirement base pre pc
  have link : (finalEntry call.cpu).reg 1 = base + 148#64 := CallSite.standardProduct.resume base pre pc
  exact ⟨target, link, (kept 2 (by decide)).trans (args.stack.trans sum.stack),
    (kept 10 (by decide)).trans (args.left.trans sum.stack),
    (kept 11 (by decide)).trans (args.right.trans (congrArg (· + 32#64) sum.stack)),
    (kept 12 (by decide)).trans (args.table.trans sum.pool),
    (kept 13 (by decide)).trans (args.result.trans sum.output), memory.trans args.memory⟩

theorem Invocation.final_inputs {base : Addr} (call : Invocation base) : FinalInputs base call.cpu :=
  call.sum_run.final_inputs (call := call)

end Crypto.Ed25519.ScalarReduce.RISCV64
