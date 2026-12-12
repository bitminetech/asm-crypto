import Proofs.RISCV64.Generated.SailKzgRootsOfUnityQualifiedDecode
import Proofs.X25519Invert.RISCV64SailRetire

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.RISCV64.SailPort

def valid : Op → Bool
  | .core op => Crypto.X25519.Invert.RISCV64.valid op
  | .shiftLeft .. => true

theorem wrapper_valid : (riscvInstructions.all fun chunk => (decodeChunk chunk).any valid) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (inside : idx < riscvInstructions.length) :
    ChunkImageDecodeAt projection decodeChunk riscvInstructions machine idx := by
  apply kzgrootsofunityqualifiedDecodeAtStarts machine profile idx
  rw [← Option.some.inj kzgrootsofunityqualifiedDecodeStartsComplete]
  exact List.mem_range.mpr inside

private theorem shift_retires (m : Machine) (s : CPU) (view : StateAgrees m s) (dst src count : Reg) :
    RetiresTo m 4 (.RTYPE (.Regidx count, .Regidx src, .Regidx dst, .SLL))
      ((Op.shiftLeft dst src count).step s) := by
  let next := setNextPC m (s.advance 4).pc
  have run := run_RTYPE next s (view.regs.next _) dst src count .SLL
  exact retireGpr_to m s view 4 _ dst _ run

theorem operands_retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : valid op = true) (mem : OperandMemory s (op.accesses s))
    (projected : projection (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize width : op.width = bytes at projected ⊢
  unfold projection at projected
  simp only at projected
  split at projected
  next count src dst =>
    obtain rfl := Option.some.inj projected
    cases count; cases src; cases dst
    subst bytes
    exact shift_retires m s view _ _ _
  next =>
    cases h : Crypto.X25519.Invert.RISCV64.instruction (bytes, ast) with
    | none => simp [h] at projected
    | some inner =>
      have shape : Op.core inner = op := by simpa [h] using projected
      subst op
      subst bytes
      exact Crypto.X25519.Invert.RISCV64.operands_retire board view even legal mem h

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
