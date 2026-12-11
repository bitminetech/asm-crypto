import Proofs.X25519Cswap

open Crypto.Baseline
open Crypto.Reference (X25519FieldWords x25519Cswap)
open Crypto.Reference.X25519Cswap (fieldValue ProjectsSwap)
open EthLib.Cryptography.X25519 (LadderState conditionalSwap)

example (swap pending : Bool) (x2 x3 z2 z3 : X25519FieldWords) :
    let x := x25519Cswap swap x2 x3
    let z := x25519Cswap swap z2 z3
    (⟨fieldValue x.1, fieldValue z.1, fieldValue x.2, fieldValue z.2, pending⟩ : LadderState) =
      conditionalSwap swap ⟨fieldValue x2, fieldValue z2, fieldValue x3, fieldValue z3, pending⟩ :=
  Crypto.Reference.X25519Cswap.ladder_projection swap pending x2 x3 z2 z3

example (swap : Bool) : Crypto.X25519Cswap.maskWord swap = 0#64 - (if swap then 1#64 else 0#64) :=
  Crypto.X25519Cswap.rfc_mask swap

namespace Crypto.X25519Cswap.ARM64

open Crypto.X25519Cswap
open X86 Crypto.RISCV64 Crypto.RISCV64.SailPort

example : BorrowedState.Equal x25519_cswap.requirements := x25519_cswap.equal

example {base} (c : Invocation base) :
    c.cpu.readReg64 .x2 = maskWord c.swap ∧ specification.stepBound c = 26 :=
  ⟨c.mask, rfl⟩

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    ProjectsSwap c.swap
      (fun i => memoryWord c.cpu.mem (c.cpu.readReg64 .x0) i.val)
      (fun i => memoryWord c.cpu.mem (c.cpu.readReg64 .x1) i.val)
      (fun i => memoryWord out.mem (c.cpu.readReg64 .x0) i.val)
      (fun i => memoryWord out.mem (c.cpu.readReg64 .x1) i.val) :=
  ⟨r.status, r.returns, r.stack, r.field⟩

end Crypto.X25519Cswap.ARM64

namespace Crypto.X25519Cswap.X86_64

open Crypto.X25519Cswap
open X86 Crypto.RISCV64 Crypto.RISCV64.SailPort

example : BorrowedState.Equal x25519_cswap.requirements := x25519_cswap.equal

example {base} (c : Invocation base) :
    c.cpu.regs.get .rdx = maskWord c.swap ∧ specification.stepBound c = 38 :=
  ⟨c.mask, rfl⟩

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧
    ProjectsSwap c.swap
      (fun i => memoryWord (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi) i.val)
      (fun i => memoryWord (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rsi) i.val)
      (fun i => memoryWord (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rdi) i.val)
      (fun i => memoryWord (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rsi) i.val) :=
  ⟨r.status, r.returns, r.stack, r.field⟩

end Crypto.X25519Cswap.X86_64

namespace Crypto.X25519Cswap.RISCV64

open Crypto.X25519Cswap
open X86 Crypto.RISCV64 Crypto.RISCV64.SailPort

example : BorrowedState.Equal x25519_cswap.requirements := x25519_cswap.equal

example {base} (c : Invocation base) :
    c.cpu.reg 12 = maskWord c.swap ∧ sailTransfer.specification.stepBound c = 34 :=
  ⟨c.mask, rfl⟩

example {base} (c : Invocation base) (out : CPU × Machine) (r : sailTransfer.specification.result c out) :
    out.1.reg 10 = 0 ∧ out.1.pc = c.cpu.reg 1 ∧ out.1.reg 2 = c.cpu.reg 2 ∧
    ProjectsSwap c.swap
      (fun i => memoryWord c.cpu.mem (c.cpu.reg 10) i.val)
      (fun i => memoryWord c.cpu.mem (c.cpu.reg 11) i.val)
      (fun i => memoryWord out.1.mem (c.cpu.reg 10) i.val)
      (fun i => memoryWord out.1.mem (c.cpu.reg 11) i.val) :=
  ⟨r.status, r.returns, r.saved _ (by decide), r.field⟩

end Crypto.X25519Cswap.RISCV64
