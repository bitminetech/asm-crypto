import Proofs.X25519Invert.RISCV64Fragments
import Proofs.X25519Invert.RISCV64Multiply
import Proofs.X25519MulStandard.RISCV64Public

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Access Addr Reg)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Mul.Standard.RISCV64 (Grants Window Window.permitted SerialResult stackBase native_registers localClobbers)

def CallSite.prepareOffset : CallSite → Nat
  | .square => 0x2e
  | .multiply => 0x58

def CallSite.destOffset : CallSite → Addr
  | .square => 0#64
  | .multiply => 32#64

def CallSite.leftOffset : CallSite → Addr
  | .square => 32#64
  | .multiply => 0#64

def CallSite.rightAddress (site : CallSite) (s : CPU) : Addr :=
  match site with
  | .square => s.reg 2#5 + 32#64
  | .multiply => s.reg 19#5

def CallSite.setup : CallSite → List Op
  | .square => [scalar (.addi 10#5 2#5 32#64) 2, scalar (.addi 11#5 2#5 32#64) 2,
      scalar (.add 12#5 0#5 2#5) 2]
  | .multiply => [scalar (.add 10#5 0#5 2#5) 2, scalar (.add 11#5 0#5 19#5) 2,
      scalar (.addi 12#5 2#5 32#64) 2]

def CallSite.prepare (site : CallSite) (s : CPU) : CPU := execute site.setup s

def CallSite.callee (site : CallSite) (s : CPU) : CPU := site.enter (site.prepare s)

def CallSite.product (site : CallSite) (s : CPU) : CPU := Crypto.Poly1305.RISCV64.execute mulProgram (site.callee s)

theorem CallSite.setup_checked (site : CallSite) : checkFragment .invert site.prepareOffset site.setup = true := by
  cases site <;> decide +kernel

theorem CallSite.prepare_effect (site : CallSite) (s : CPU) :
    let out := site.prepare s
    out.pc = s.pc + 6#64 ∧ out.reg 10#5 = s.reg 2#5 + site.leftOffset ∧
      out.reg 11#5 = site.rightAddress s ∧ out.reg 12#5 = s.reg 2#5 + site.destOffset ∧
      out.mem = s.mem ∧ (∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → out.reg r = s.reg r) := by
  cases site <;>
    simp (config := {decide := true}) [CallSite.prepare, CallSite.setup, CallSite.leftOffset, CallSite.rightAddress, CallSite.destOffset, execute, scalar,
      Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]
  all_goals
    intro r r0 r1 r2
    have n0 : r.toNat ≠ 10 := fun h => r0 (BitVec.eq_of_toNat_eq h)
    have n1 : r.toNat ≠ 11 := fun h => r1 (BitVec.eq_of_toNat_eq h)
    have n2 : r.toNat ≠ 12 := fun h => r2 (BitVec.eq_of_toNat_eq h)
    by_cases z : r = 0#5 <;> simp [Vector.getElem_set, n0, n1, n2, Ne.symm n0, Ne.symm n1, Ne.symm n2, z]

theorem CallSite.data_grants (site : CallSite) (s : CPU) : DataGrants site.setup s := by
  cases site <;> exact ⟨rfl, rfl, rfl, trivial⟩

theorem CallSite.enter_keeps (site : CallSite) (s : CPU) (r : Reg) (notLink : r ≠ 1#5) :
    (site.enter s).reg r = s.reg r := by
  rw [site.effect]
  change (s.put 1#5 (s.pc + 4#64)).reg r = _
  by_cases z : r = 0#5
  · subst r; rfl
  · simp [Crypto.RISCV64.reg_put, notLink, z]

structure StackGrants (s : CPU) : Prop where
  aligned : (s.reg 2#5).toNat % 8 = 0
  squareRead : s.mem.canRead (s.reg 2#5) 32 = true
  squareWrite : s.mem.canWrite (s.reg 2#5) 32 = true
  inputAligned : (s.reg 19#5).toNat % 8 = 0
  inputRead : s.mem.canRead (s.reg 19#5) 32 = true
  accumRead : s.mem.canRead (s.reg 2#5 + 32#64) 32 = true
  accumWrite : s.mem.canWrite (s.reg 2#5 + 32#64) 32 = true
  scratchRead : s.mem.canRead (s.reg 2#5 - 64#64) 64 = true
  scratchWrite : s.mem.canWrite (s.reg 2#5 - 64#64) 64 = true

private theorem aligned_offset (p : Addr) (offset : Addr) (aligned : p.toNat % 8 = 0)
    (multiple : offset.toNat % 8 = 0) : (p + offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  have mod : (8 : Nat) ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ mod, Nat.add_mod, aligned, multiple]

theorem CallSite.callee_grants (site : CallSite) (s : CPU) (g : StackGrants s) : Grants (site.callee s) := by
  obtain ⟨_, target, left, right, memory, stable⟩ := site.prepare_effect s
  have mem : (site.callee s).mem = s.mem := by
    change (site.enter (site.prepare s)).mem = _
    rw [site.effect]
    exact memory
  have stack : (site.callee s).reg 2#5 = s.reg 2#5 :=
    (site.enter_keeps _ _ (by decide)).trans (stable _ (by decide) (by decide) (by decide))
  have a : (site.callee s).reg 10#5 = s.reg 2#5 + site.leftOffset := (site.enter_keeps _ _ (by decide)).trans target
  have b : (site.callee s).reg 11#5 = site.rightAddress s := (site.enter_keeps _ _ (by decide)).trans left
  have c : (site.callee s).reg 12#5 = s.reg 2#5 + site.destOffset := (site.enter_keeps _ _ (by decide)).trans right
  have aligned : (s.reg 2#5 + 32#64).toNat % 8 = 0 := aligned_offset _ _ g.aligned (by decide)
  have hScratch : (s.reg 2#5 - 64#64).toNat % 8 = 0 := by
    rw [BitVec.sub_eq_add_neg]
    exact aligned_offset _ _ g.aligned (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((site.callee s).reg 10#5).toNat % 8 = 0 ∧ (site.callee s).mem.canRead ((site.callee s).reg 10#5) 32 = true
    rw [a, mem]
    cases site with
    | square => exact ⟨aligned, g.accumRead⟩
    | multiply => simpa only [CallSite.leftOffset, BitVec.add_zero] using And.intro g.aligned g.squareRead
  · change ((site.callee s).reg 11#5).toNat % 8 = 0 ∧ (site.callee s).mem.canRead ((site.callee s).reg 11#5) 32 = true
    rw [b, mem]
    cases site with
    | square => exact ⟨aligned, g.accumRead⟩
    | multiply => exact ⟨g.inputAligned, g.inputRead⟩
  · change (((site.callee s).reg 2#5) - 64#64).toNat % 8 = 0
    rwa [stack]
  · change (site.callee s).mem.canRead ((site.callee s).reg 2#5 - 64#64) 64 = true
    rw [stack, mem]
    exact g.scratchRead
  · change (site.callee s).mem.canWrite ((site.callee s).reg 2#5 - 64#64) 64 = true
    rw [stack, mem]
    exact g.scratchWrite
  · change ((site.callee s).reg 12#5).toNat % 8 = 0 ∧ (site.callee s).mem.canWrite ((site.callee s).reg 12#5) 32 = true
    rw [c, mem]
    cases site with
    | square => simpa only [CallSite.destOffset, BitVec.add_zero] using And.intro g.aligned g.squareWrite
    | multiply => exact ⟨aligned, g.accumWrite⟩

theorem CallSite.product_keeps (site : CallSite) (s : CPU) (r : Reg)
    (notLink : r ≠ 1#5) (notArg0 : r ≠ 10#5) (notArg1 : r ≠ 11#5) (notArg2 : r ≠ 12#5)
    (kept : r ∉ localClobbers) : (site.product s).reg r = s.reg r := by
  exact (native_registers _ r kept).trans ((site.enter_keeps _ r notLink).trans
    ((site.prepare_effect s).2.2.2.2.2 r notArg0 notArg1 notArg2))

end Crypto.X25519.Invert.RISCV64
