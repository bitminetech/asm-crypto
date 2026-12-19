import Proofs.P256PointLoad.RISCVFieldPath
import Proofs.P256PointLoad.OtherParsing
import Proofs.P256ModMul.RISCVTrace

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.AES128CTR.RISCV64 (observations)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

structure SamePublic {base : Addr} (a b : Invocation base) : Prop where
  input : (inputAt a.cpu).base = (inputAt b.cpu).base
  output : (outputAt a.cpu).base = (outputAt b.cpu).base
  stack : a.cpu.reg 2 = b.cpu.reg 2
  link : a.cpu.reg 1 = b.cpu.reg 1
  key : bytesAt a.cpu.mem (inputAt a.cpu).base = bytesAt b.cpu.mem (inputAt b.cpu).base

structure PublicAddresses (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  input : s.reg 18 = t.reg 18
  output : s.reg 9 = t.reg 9
  constants : s.reg 27 = t.reg 27

theorem SamePublic.addresses {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} (left : Engine a s) (right : Engine b t) (pc : s.pc = t.pc) : PublicAddresses s t := by
  refine ⟨pc, ?_, left.input.trans (same.input.trans right.input.symm),
    left.output.trans (same.output.trans right.output.symm), left.pool.trans right.pool.symm⟩
  rw [left.stack, right.stack, same.stack]

private theorem argument_public {s t : CPU} (same : PublicAddresses s t) (arg : ArgumentAddress) :
    argumentValue s arg = argumentValue t arg := by
  cases arg with
  | stack off => exact congrArg (· + off) same.stack
  | output off => exact congrArg (· + off) same.output
  | encoding => exact congrArg (· + 72#64) same.constants
  | coefficient => exact congrArg (· + 0x1056#64) same.pc

theorem child_public (i : Fin 9) {base : Addr} {s t : CPU} (same : PublicAddresses s t)
    (pa : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (pb : t.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    Crypto.Ed25519.ScalarAdd.RISCV64.SameAddresses (entered i s) (entered i t) := by
  have left := enter_call_effect i base s pa
  have right := enter_call_effect i base t pb
  exact ⟨left.pc.trans right.pc.symm,
    left.left.trans ((argument_public same _).trans right.left.symm),
    left.right.trans ((argument_public same _).trans right.right.symm),
    left.constants.trans (same.constants.trans right.constants.symm),
    left.target.trans ((argument_public same _).trans right.target.symm),
    left.link.trans right.link.symm, left.stack.trans (same.stack.trans right.stack.symm)⟩

theorem observations_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map Crypto.AES128CTR.RISCV64.Op.core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change op.accesses s :: observations (rest.map Crypto.AES128CTR.RISCV64.Op.core) (op.step s) =
      op.accesses s :: Crypto.Poly1305.RISCV64.observations rest (op.step s)
    rw [ih]

theorem field_public (op : ARM64.FieldOp) {s t : CPU} (same : Crypto.Ed25519.ScalarAdd.RISCV64.SameAddresses s t) :
    observations (fieldCode op) s = observations (fieldCode op) t := by
  cases op
  · have common : PublicFlow Crypto.P256.ModMul.RISCV64.initialRegisters s t := by
      refine ⟨same.pc, ?_⟩
      intro r held
      simp only [Crypto.P256.ModMul.RISCV64.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
      rcases held with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [same.link, same.stack, same.left, same.right, same.modulus, same.result]
    simpa only [fieldCode, observations_core] using Crypto.Ed25519.ScalarMul.RISCV64.public_trace common
  · exact Crypto.Ed25519.ScalarAdd.RISCV64.public_trace same
  · exact Crypto.Secp256k1.ModSub.RISCV64.public_trace same

theorem call_public (i : Fin 9) {base : Addr} {s t : CPU} (same : PublicAddresses s t)
    (pa : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (pb : t.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    fieldTrace i s = fieldTrace i t := by
  let registers : List Reg := [0, 2, 9, 18, 27]
  have initial : PublicFlow registers s t := by
    refine ⟨same.pc, ?_⟩
    intro r member
    simp only [registers, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    exacts [(Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm,
      same.stack, same.output, same.input, same.constants]
  have accepted : ∀ j : Fin 9, (Crypto.Poly1305.RISCV64.publicPath (callPath j) registers).isSome = true :=
    by decide +kernel
  obtain ⟨_, traced⟩ := Option.isSome_iff_exists.mp (accepted i)
  have arguments := (Crypto.Poly1305.RISCV64.public_path traced initial).1
  simp only [fieldTrace, argumentTrace, observations_core, arguments,
    field_public (operationAt i) (child_public i same pa pb)]

theorem field_trace_length (i : Fin 9) (s : CPU) :
    (fieldTrace i s).length = (callPath i).length + (fieldCode (operationAt i)).length := by
  simp only [fieldTrace, argumentTrace, List.length_append,
    Crypto.AES128CTR.RISCV64.observations_length, List.length_map]

end Crypto.P256.PointLoad.RISCV64
