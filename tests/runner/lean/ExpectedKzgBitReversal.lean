import Proofs.KzgBitReversalEqual

open Crypto.Baseline
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)

namespace Crypto.KzgBitReversal

example {bits : Nat} (i : Index bits) :
    (reversed bits i).val = EthLib.Cryptography.Kzg.BitReversal.reverseBits i.val (2 ^ bits) :=
  reversed_eq_ethlib bits i

example {bits : Nat} {A : Type} (source : Index bits → A) :
    Array.ofFn (reference source) = bitReversalPermutation (Array.ofFn source) :=
  reference_eq_ethlib source

namespace ARM64

example : BorrowedState.Equal kzg_bit_reversal.requirements := kzg_bit_reversal.equal

example {base} (c : Invocation base) (out : Crypto.ARM64.CallFrame.State) (fpcr : BitVec 32)
    (r : specification.result (c, fpcr) out) :
    out.cpu.readReg64 .x0 = 0 ∧ out.fpcr = fpcr ∧
    Array.ofFn (entries (bits := c.bits) (stride := c.stride) (c.cpu.readReg64 .x0) out.cpu.mem.read8) =
      bitReversalPermutation
        (Array.ofFn (entries (bits := c.bits) (stride := c.stride) (c.cpu.readReg64 .x0) c.cpu.mem.read8)) :=
  ⟨r.1.status, r.2, r.1.result⟩

end ARM64

namespace X86_64

example : BorrowedState.Equal kzg_bit_reversal.requirements := kzg_bit_reversal.equal

example {base} (c : Invocation base) (out : X86.Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧
    Array.ofFn (entries (bits := c.bits) (stride := c.stride) (c.cpu.regs.get .rdi) out.mem.read) =
      bitReversalPermutation
        (Array.ofFn (entries (bits := c.bits) (stride := c.stride) (c.cpu.regs.get .rdi) c.cpu.mem.read)) :=
  ⟨r.abi.status, r.values⟩

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine)

example : BorrowedState.Equal kzg_bit_reversal.requirements := kzg_bit_reversal.equal

example {base} (c : Invocation base) (out : CPU × Machine)
    (r : sailTransfer.specification.result c out) :
    out.1.reg 10#5 = 0 ∧
    Array.ofFn (entries (bits := c.bits) (stride := c.stride) (c.cpu.reg 10#5) out.1.mem.read8) =
      bitReversalPermutation
        (Array.ofFn (entries (bits := c.bits) (stride := c.stride) (c.cpu.reg 10#5) c.cpu.mem.read8)) :=
  ⟨r.status, r.values⟩

end RISCV64
end Crypto.KzgBitReversal
