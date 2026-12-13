import Proofs.Ed25519Verify.RISCV64ScalarRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg Width)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Poly1305.RISCV64 (Op dataEvents execute scalar)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register)
open private store from Proofs.Ed25519Verify.RISCV64FinalBlocks

inductive FlagBlock | compared | rejected

def FlagBlock.localBlock : FlagBlock → LocalBlock
  | .compared => .flag
  | .rejected => .rejectScalar

def FlagBlock.value : FlagBlock → CPU → Addr
  | .compared, s => s.reg 6#5
  | .rejected, _ => 0#64

theorem flagEffect (block : FlagBlock) (s : CPU) :
    (execute block.localBlock.code s).mem = s.mem.write64 (s.reg 19#5) (block.value s) ∧
    (execute block.localBlock.code s).pc = s.pc + (match block with | .compared => 14#64 | .rejected => 6#64) ∧
    (execute block.localBlock.code s).reg 10#5 = 0#64 := by
  cases block with
  | rejected =>
    have a := scalarReject_effect s
    exact ⟨a.mem, a.pc, a.status⟩
  | compared =>
    simp (config := {decide := true}) [FlagBlock.localBlock, LocalBlock.code, FlagBlock.value, flagCode,
      store, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Width.store, CPU.reg,
      CPU.put, CPU.advance, CPU.write, BitVec.add_assoc]

theorem flagData (block : FlagBlock) (s : CPU) :
    dataEvents block.localBlock.code s = [.write (s.reg 19#5) .double] := by
  cases block <;>
    simp (config := {decide := true}) [FlagBlock.localBlock, LocalBlock.code, flagCode, scalarRejectCode,
      store, execute, scalar, dataEvents, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_zero]

set_option maxRecDepth 16000 in
theorem flag_run {scope : BorrowScope} {base : Addr} {root s : CPU} (block : FlagBlock)
    (text : CallerText image base extent s)
    (held : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i))
    (pc : s.pc = base + BitVec.ofNat 64 block.localBlock.offset)
    (even : base.toNat % 2 = 0) (loc : Locals root s)
    (area : WriteArea scope s (flagArea root)) (aligned : (root.reg 13#5).toNat % 8 = 0)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ next out, Progress scope env tick m s (observePolyCode block.localBlock.code s) next out ∧
      out.pc = base + 422#64 ∧ out.reg 10#5 = 0#64 ∧ Locals root out ∧ KeepsPlatform s out ∧
      (∀ p, scope.protected p → out.mem.read8 p = (s.mem.write64 (flagArea root).base (block.value s)).read8 p) := by
  have grants : ∀ a ∈ dataEvents block.localBlock.code (view scope s),
      a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [flagData, view_register, loc.2.2.2.2]
    intro a used
    rcases List.mem_singleton.mp used with rfl
    have granted := write_word area 0 (by change 0 + 8 ≤ 8; decide) (by simpa only [flagArea, BitVec.add_zero] using aligned)
    simpa only [flagArea, BitVec.add_zero] using granted
  obtain ⟨next, out, ran, result⟩ := local_run block.localBlock text held pc even grants env tick m board state
  have e := flagEffect block s
  refine ⟨next, out, ran, ?_, (result.reg _).trans e.2.2, result.locals loc, result.platform, ?_⟩
  · rw [result.pc, e.2.1, pc, BitVec.add_assoc]
    cases block <;> rfl
  · intro p h
    rw [result.bytes _ h, e.1, loc.2.2.2.2]
    rfl

end Crypto.Ed25519.Verify.RISCV64
