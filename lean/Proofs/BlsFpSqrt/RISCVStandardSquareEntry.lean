import Proofs.BlsFpSqrt.RISCVStandardPowered

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Poly1305.RISCV64 (Replay execute loaded CodeGrants DataGrants)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Poly1305.RISCV64 (Op scalar)

def squareEntry (base : Addr) (s : CPU) := entryState base 1 (execute squareArguments s)

structure SquareArgs (s out : CPU) : Prop where
  pc : out.pc = s.pc + 6#64
  mem : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  result : out.reg 12#5 = s.reg 2#5 + 48#64
  left : out.reg 10#5 = s.reg 2#5
  right : out.reg 11#5 = s.reg 2#5
  savedInput : out.reg 18#5 = s.reg 18#5
  savedOutput : out.reg 9#5 = s.reg 9#5

theorem square_args (s : CPU) : SquareArgs s (execute squareArguments s) := by
  constructor <;>
    simp (config := {decide := true}) [squareArguments, execute, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, BitVec.add_assoc]
  all_goals exact Crypto.RISCV64.reg_zero s

private theorem entry_keeps (base : Addr) (s : CPU) (r : Reg) (neq : r ≠ 1#5) (nonzero : r ≠ 0) :
    (entryState base 1 s).reg r = s.reg r := by
  have project (q : CPU) (pc : Addr) : ({ q with pc := pc } : CPU).reg r = q.reg r := rfl
  rw [entryState, project, Crypto.RISCV64.reg_put, if_neg nonzero, if_neg neq]

private theorem entry_link (base : Addr) (s : CPU) :
    (entryState base 1 s).reg 1#5 = base + 58#64 := by
  have project (q : CPU) (pc : Addr) : ({ q with pc := pc } : CPU).reg 1#5 = q.reg 1#5 := rfl
  rw [entryState, project, Crypto.RISCV64.reg_put, if_neg (by decide : (1#5 : Reg) ≠ 0), if_pos rfl]
  change base + 54#64 + 4#64 = _
  rw [BitVec.add_assoc]
  rfl

private theorem entry_memory (base : Addr) (s : CPU) : (entryState base 1 s).mem = s.mem := by
  have project (q : CPU) (pc : Addr) : ({ q with pc := pc } : CPU).mem = q.mem := rfl
  rw [entryState, project, Crypto.RISCV64.memory_put]

structure ReadyToSquare {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  pc : out.pc = calleeBase base 1
  mem : out.mem = s.mem
  stack : out.reg 2#5 = c.cpu.reg 2#5 - 208#64
  result : out.reg 12#5 = (squareArea c.cpu).base
  left : out.reg 10#5 = (candidateArea c.cpu).base
  right : out.reg 11#5 = (candidateArea c.cpu).base
  savedInput : out.reg 18#5 = (inputArea c.cpu).base
  savedOutput : out.reg 9#5 = (outputArea c.cpu).base
  link : out.reg 1#5 = base + 58#64

theorem square_address (s : CPU) : (squareArea s).base = s.reg 2#5 - 208#64 + 48#64 := by
  change s.reg 2#5 - 1216#64 + 1056#64 = s.reg 2#5 - 208#64 + 48#64
  bv_omega

theorem square_entry {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    ReadyToSquare c s (squareEntry base s) := by
  have a := square_args s
  have eqSp := a.stack.trans p.stack
  have keeps (r : Reg) (neq : r ≠ 1#5) (nonzero : r ≠ 0) :=
    entry_keeps base (execute squareArguments s) r neq nonzero
  refine ⟨rfl, (entry_memory _ _).trans a.mem, (keeps 2 (by decide) (by decide)).trans eqSp,
    ?_, ?_, ?_, (keeps 18 (by decide) (by decide)).trans (a.savedInput.trans p.input),
    (keeps 9 (by decide) (by decide)).trans (a.savedOutput.trans p.output), entry_link _ _⟩
  · exact (keeps 12 (by decide) (by decide)).trans (a.result.trans
      ((congrArg (· + 48#64) p.stack).trans (square_address c.cpu).symm))
  · exact (keeps 10 (by decide) (by decide)).trans (a.left.trans (p.stack.trans (candidate_address c.cpu).symm))
  · exact (keeps 11 (by decide) (by decide)).trans (a.right.trans (p.stack.trans (candidate_address c.cpu).symm))

theorem square_replay {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s)
    (code : loaded Crypto.BlsFpSqrt.Standard.riscvInstructions base s) (right : CodeGrants Crypto.BlsFpSqrt.Standard.riscvInstructions base s) :
    ∃ events, Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base s (squareArguments ++ [call 1]) events (squareEntry base s) := by
  have grant : DataGrants (squareArguments ++ [call 1]) s := ⟨rfl, rfl, rfl, rfl, trivial⟩
  obtain ⟨events, replay⟩ := wrapper_fragment spans_checked.2.1 p.pc code right grant
  have called : execute (squareArguments ++ [call 1]) s = squareEntry base s := by
    rw [execute_append]
    have singleton (s : CPU) : execute [call 1] s = (call 1).step s := rfl
    rw [singleton]
    apply call_effect
    rw [(square_args s).pc, p.pc, BitVec.add_assoc]
    rfl
  exact ⟨events, called ▸ replay⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
