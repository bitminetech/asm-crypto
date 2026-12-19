import Proofs.BlsCoreVerifyPoint.RISCVDispatch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr reg_put reg_advance pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

structure Entered (site : CallSite) (base : Addr) (s t : CPU) : Prop where
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  fourth : t.reg 13#5 = site.fourth s
  slot : t.reg 21#5 = site.slot s
  point : t.reg 20#5 = s.reg 20#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  link : t.reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4)
  pc : t.pc = base + BitVec.ofInt 64 site.delta
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5

theorem entered_effect (site : CallSite) (base : Addr) (s : CPU) :
    Entered site base s (entered site base s) := by
  have p := prepare_effect site s
  have reg (r : Crypto.RISCV64.Reg) : (entered site base s).reg r =
      ((execute site.arguments s).put 1#5 (base + BitVec.ofNat 64 (site.offset + 4))).reg r := rfl
  constructor <;> first | exact p.memory | rfl |
    (rw [reg, reg_put]; simp (config := {decide := true}) [p.first,p.second,p.third,p.fourth,p.slot,
      p.point,p.stack])
  · exact p.gp
  · exact p.tp

theorem keeps_key (site : CallSite) (base : Addr) (s : CPU) :
    (entered site base s).reg 9 = s.reg 9 ∧
    (entered site base s).reg 18 = s.reg 18 ∧
    (entered site base s).reg 19 = s.reg 19 := by
  cases site <;> simp (config := {decide := true}) [entered,CallSite.arguments,move,address,insn,execute,Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance]

theorem tag_address (s : CPU) (base : Addr)
    (pc : s.pc = base + BitVec.ofNat 64 CallSite.hash.start) :
    CallSite.hash.second s = base + BitVec.ofInt 64 Crypto.BlsCoreVerifyPoint.Image.riscvDstDelta := by
  simp only [CallSite.second,pc,BitVec.add_assoc]
  rfl

#print axioms entered_effect
#print axioms keeps_key
#print axioms tag_address

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
