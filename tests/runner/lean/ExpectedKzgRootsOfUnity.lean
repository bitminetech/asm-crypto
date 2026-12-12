import Proofs.KzgRootsOfUnity

set_option autoImplicit false

namespace ExpectedKzgRootsOfUnity

open Crypto.Baseline
open Crypto.Kzg.RootsOfUnity
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computeRootsOfUnity computePowers)

abbrev ARM := Qualified.ARM64.kzg_roots_of_unity.requirements
abbrev X86 := Qualified.X86_64.kzg_roots_of_unity.requirements
abbrev RISCV := Qualified.RISCV64.kzg_roots_of_unity.requirements

example : Stateless.Equal ARM := Qualified.ARM64.kzg_roots_of_unity.equal
example : Stateless.Equal X86 := Qualified.X86_64.kzg_roots_of_unity.equal
example : Stateless.Equal RISCV := Qualified.RISCV64.kzg_roots_of_unity.equal

def ExpectedTable (m : Arm64.Memory) (p : Address) (order : Nat) : Prop :=
  ∀ i : Fin order,
    let w := (Crypto.P256.ModAdd.RISCV64.readLimbs m (p + BitVec.ofNat 64 (32 * i.val))).value
    w < Crypto.Kzg.FrSub.modulus ∧
    toLE 32 w = Crypto.Kzg.FrInverse.encode ((computeRootsOfUnity order)[i.val]'(by simp)) ∧
    Crypto.Kzg.FrInverse.decode (toLE 32 w) = (computeRootsOfUnity order)[i.val]'(by simp)

set_option maxHeartbeats 2000000 in
theorem checked_table {m : Arm64.Memory} {p : Address} {n : Nat} (h : TableContract m p n) :
    ExpectedTable m p n := by
  intro i
  obtain ⟨canonical, bytes, decoded⟩ := h i
  simp only [reference, Array.getElem_map] at bytes
  exact ⟨canonical, bytes, decoded⟩

example (n : Nat) : computeRootsOfUnity n = computePowers (root n) n := upstream_roots n

example {base : Address} (call : Qualified.ARM64.Call base) (out : Arm64.State)
    (h : Qualified.ARM64.specification.result call out) :
    out.pc = call.cpu.readReg64 .lr ∧ out.sp = call.cpu.sp ∧ out.readReg64 .x0 = 0 ∧
    ExpectedTable out.mem (call.cpu.readReg64 .x1) call.order :=
  ⟨h.pc, h.stack, h.status, checked_table h.table⟩

example {base : Address} (call : Qualified.X86_64.Call base) (out : X86.Cpu)
    (h : Qualified.X86_64.specification.result call out) :
    out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0 ∧
    ExpectedTable (Crypto.X86_64.byteView out.mem) (call.cpu.regs.get .rsi) call.order :=
  ⟨h.1.pc, h.1.stack, h.1.status, checked_table h.2⟩

example {base : Address} (call : Qualified.RISCV64.Call base) (out : Crypto.RISCV64.CPU)
    (h : Qualified.RISCV64.symbolic.result call out) :
    out.pc = call.cpu.reg 1#5 ∧ out.reg 2#5 = call.cpu.reg 2#5 ∧ out.reg 10#5 = 0 ∧
    ExpectedTable out.mem (call.cpu.reg 11#5) call.order :=
  ⟨h.1.pc, h.1.stack, h.1.status, checked_table h.2⟩

end ExpectedKzgRootsOfUnity
