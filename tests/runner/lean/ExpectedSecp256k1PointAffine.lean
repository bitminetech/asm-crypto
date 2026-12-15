import Proofs.Secp256k1PointAffine

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

open Crypto.Baseline
open EthLib.Cryptography.Secp256k1 (Fp)

namespace Crypto.Secp256k1.PointAffine

private def affine (x y z : Nat) : Nat × Nat :=
  let a : Fp := ⟨x % Fp.modulus, Nat.mod_lt _ (by decide +kernel)⟩
  let b : Fp := ⟨y % Fp.modulus, Nat.mod_lt _ (by decide +kernel)⟩
  let c : Fp := ⟨z % Fp.modulus, Nat.mod_lt _ (by decide +kernel)⟩
  let inv := EthLib.Cryptography.Fin.inverse c
  ((a * inv).val, (b * inv).val)

private theorem reference_eq (x y z : Nat) (hx : x < prime) (hy : y < prime) (hz : z < prime) :
    reference ⟨ofResidue x hx, ofResidue y hy, ofResidue z hz⟩ = affine x y z := by
  have val (n : Nat) (h : n < prime) : (ofResidue n h).raw.val = n :=
    EthLib.Cryptography.Word64.rawOfNat_val n (h.trans (by decide +kernel))
  unfold affine reference
  simp only [val, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]

namespace ARM64.secp256k1_point_affine

open Crypto.P256.ModAdd.ARM64 (readLimbs)

example : Stateless.Equal framed.requirements := equal

example {base : Address} (c : Call base) (out : FramedCPU) (h : framed.result c out) :
    let s := c.input.cpu
    out.cpu.readReg64 .x0 = 0 ∧ out.cpu.sp = s.sp ∧ out.cpu.pc = s.readReg64 .lr ∧
    out.fpcr = c.fpcr ∧ Crypto.ARM64.Imported.ModeledCPUABI s out.cpu ∧
    ((readLimbs out.cpu.mem (s.readReg64 .x1)).value, (readLimbs out.cpu.mem (s.readReg64 .x1 + 32#64)).value) =
      affine (readLimbs s.mem (s.readReg64 .x0)).value (readLimbs s.mem (s.readReg64 .x0 + 32#64)).value
        (readLimbs s.mem (s.readReg64 .x0 + 64#64)).value := by
  refine ⟨h.1.success, h.1.stack, h.1.returns, h.2, h.1.abi, ?_⟩
  have checked := h.1.output.trans (reference_eq (inputValue c.input.cpu 0) (inputValue c.input.cpu 1)
    (inputValue c.input.cpu 2) (c.input.invocation.canonical 0)
    (c.input.invocation.canonical 1) (c.input.invocation.canonical 2))
  simpa only [inputValue, inputBuffer, show (32 : Nat) * (0 : Fin 3).val = 0 from rfl,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using checked

end ARM64.secp256k1_point_affine

namespace X86_64.secp256k1_point_affine

open Crypto.P256.ModMul.X86_64 (readLimbs)

example : Stateless.Equal specification.requirements := equal

example {base : Address} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    let s := c.cpu
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    ((readLimbs out.mem (s.regs.get .rsi)).value, (readLimbs out.mem (s.regs.get .rsi + 32#64)).value) =
      affine (readLimbs s.mem (s.regs.get .rdi)).value (readLimbs s.mem (s.regs.get .rdi + 32#64)).value
        (readLimbs s.mem (s.regs.get .rdi + 64#64)).value := by
  refine ⟨h.success, h.stack, h.returns, ?_⟩
  have checked := h.output.trans (reference_eq (inputValue c.cpu 0) (inputValue c.cpu 1)
    (inputValue c.cpu 2) (c.invocation.canonical 0)
    (c.invocation.canonical 1) (c.invocation.canonical 2))
  simpa only [inputValue, inputBuffer, show (32 : Nat) * (0 : Fin 3).val = 0 from rfl,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using checked

end X86_64.secp256k1_point_affine

namespace RISCV64.secp256k1_point_affine

open Crypto.P256.ModAdd.RISCV64 (readLimbs)

example : Stateless.Equal sailTransfer.specification.requirements := equal

example {base : Address} (c : Call base) (out : Crypto.RISCV64.CPU) (h : symbolic.result c out) :
    let s := c.cpu
    out.reg 10 = 0 ∧ out.reg 2 = s.reg 2 ∧ out.pc = s.reg 1 ∧
    ((readLimbs out.mem (s.reg 11)).value, (readLimbs out.mem (s.reg 11 + 32#64)).value) =
      affine (readLimbs s.mem (s.reg 10)).value (readLimbs s.mem (s.reg 10 + 32#64)).value
        (readLimbs s.mem (s.reg 10 + 64#64)).value := by
  refine ⟨h.success, h.stack, h.returns, ?_⟩
  have checked := h.output.trans (reference_eq (inputValue c.cpu 0) (inputValue c.cpu 1)
    (inputValue c.cpu 2) (c.invocation.canonical 0)
    (c.invocation.canonical 1) (c.invocation.canonical 2))
  simpa only [inputValue, inputBuffer, show (32 : Nat) * (0 : Fin 3).val = 0 from rfl,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using checked

end RISCV64.secp256k1_point_affine

end Crypto.Secp256k1.PointAffine
