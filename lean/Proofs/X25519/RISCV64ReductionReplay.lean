import Proofs.X25519.RISCV64FinalLoad
import Proofs.X25519.RISCV64FieldReplay
import Proofs.X25519.RISCV64TopOperands
import Proofs.X25519.RISCV64Outcome
import Proofs.RISCV64.RegionPermissions

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access InRegion)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (execute)

def reductionProgram : List Op := reduction.map extend

private theorem load_grants {s : CPU} (area : InverseArea s) :
    accessGrants loadProduct s := by
  have read (off : Nat) (fits : off + 8 ≤ 32) (multiple : off % 8 = 0) :
      (Access.read (s.reg 2 + 480#64 + BitVec.ofNat 64 off) .double).permitted s.mem = true :=
    InRegion.permitted_read ⟨off, fits, multiple, rfl⟩ (area.slot_align .temp) (area.slot_read .temp)
  have r0 := read 0 (by decide) (by decide)
  have r8 := read 8 (by decide) (by decide)
  have r16 := read 16 (by decide) (by decide)
  have r24 := read 24 (by decide) (by decide)
  simp (config := {decide := true}) [loadProduct, accessGrants,
    Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.put, BitVec.add_assoc] at r0 r8 r16 r24 ⊢
  exact ⟨r0, r8, r16, r24⟩

private theorem reduction_pure : ∀ op ∈ reductionProgram, ∀ s, (op.accesses s).drop 1 = [] :=
  no_memory (by decide +kernel)

theorem reduce_product_replay {base : Addr} {s : CPU} (pc : s.pc = base + 446#64)
    (even : base.toNat % 2 = 0) (images : NativeImages base s) (area : InverseArea s) :
    NativePath base s (symbolicTrace loadProduct s ++ symbolicTrace reductionProgram (run loadProduct s))
      (reduceProduct s) := by
  have input := top_fragment (ops := loadProduct) (by decide +kernel) pc (images.grants .top even) (load_grants area)
  have atReduce : (run loadProduct s).pc = base + 454#64 := by
    rw [(load_product s).2.2.2.2, pc, BitVec.add_assoc]
    rfl
  have math := top_fragment (ops := reductionProgram) (by decide +kernel) atReduce
    ((input.images images).grants .top even) (pure_operands reduction_pure)
  exact input.append math

set_option maxRecDepth 8192 in
theorem reduce_product_frame (s : CPU) :
    let out := reduceProduct s
    out.pc = s.pc + 170#64 ∧ out.reg 2 = s.reg 2 ∧ out.reg 18 = s.reg 18 ∧ out.mem = s.mem := by
  let loaded := run loadProduct s
  obtain ⟨_, mem, stack, dst, pc⟩ := load_product s
  change (run reductionProgram loaded).pc = _ ∧ _
  have linear : reductionProgram.all Op.linear = true := by decide +kernel
  have fixed : fixedCheck [2#5,18#5] reductionProgram = true := by decide +kernel
  refine ⟨?_, (fixed_regs (s := loaded) fixed (by decide)).trans stack,
    (fixed_regs (s := loaded) fixed (by decide)).trans dst, ?_⟩
  · rw [run_linear_pc loaded linear, show loaded.pc = _ from pc, BitVec.add_assoc]
    rfl
  · exact (run_readonly_mem (ops := reductionProgram) loaded (by decide +kernel)).trans mem

end Crypto.X25519.Ladder.RISCV64
