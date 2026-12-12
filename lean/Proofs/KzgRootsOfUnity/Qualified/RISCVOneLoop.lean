import Proofs.KzgRootsOfUnity.Qualified.RISCVPower

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64

private theorem register_projection (s : CPU) (pc : Addr) (mem : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

private theorem register_after_put (s : CPU) (pc : Addr) (mem : Arm64.Memory) (w r : Reg) (v : Addr) :
    (CPU.mk pc (s.put w v).regs mem).reg r = (s.put w v).reg r := rfl

attribute [local simp] register_projection register_after_put

structure OneRound (s out : CPU) : Prop where
  pc : out.pc = if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc
  source : out.reg 29#5 = s.reg 29#5 + 8#64
  dest : out.reg 30#5 = s.reg 30#5 + 8#64
  count : out.reg 7#5 = s.reg 7#5 - 1#64
  memory : out.mem = s.mem.write64 (s.reg 30#5) (s.mem.read64 (s.reg 29#5))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem copy_once (s : CPU) : OneRound s (runCode oneLoop s) := by
  have after : s.reg 7#5 + -1#64 = s.reg 7#5 - 1#64 := by rw [BitVec.sub_eq_add_neg]
  by_cases last : s.reg 7#5 = 1#64
  · constructor <;>
      simp (config := {decide := true}) [runCode, oneLoop, Op.step, scalar,
        Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
        Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Width.load, Width.store, Arm64.Memory.readSized, Branch.taken, last, BitVec.add_assoc]
  · have nonzero : s.reg 7#5 + 18446744073709551615#64 ≠ 0#64 := by
      intro h
      apply last
      have h' := congrArg (· + 1#64) h
      change (s.reg 7#5 + -1#64) + 1#64 = 1#64 at h'
      rw [after, BitVec.sub_add_cancel] at h'
      exact h'
    constructor <;>
      simp (config := {decide := true}) [runCode, oneLoop, Op.step, scalar,
        Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
        Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Width.load, Width.store, Arm64.Memory.readSized, Branch.taken, if_neg last, nonzero,
        BitVec.add_assoc, BitVec.sub_eq_add_neg]

theorem copy_access (s : CPU)
    (source : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (dest : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants oneLoop s := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, trivial⟩
  · change (Access.read (s.reg 29#5 + 0#64) .double).permitted s.mem && true = true
    simpa using source
  · change (Access.write (((s.advance 4).put 28#5 _).reg 30#5 + 0#64) .double).permitted s.mem && true = true
    simpa using dest

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
