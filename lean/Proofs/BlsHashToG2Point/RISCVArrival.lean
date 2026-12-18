import Proofs.BlsHashToG2Point.RISCVPositions
import Proofs.BlsHashToG2Point.RISCVDispatch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr reg_put reg_advance pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

structure Entered (site : CallSite) (base : Addr) (s t : CPU) : Prop where
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  work : t.reg 19#5 = s.reg 19#5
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
  have fixed : (execute site.arguments s).reg 3#5 = s.reg 3#5 ∧
      (execute site.arguments s).reg 4#5 = s.reg 4#5 := by
    cases site <;> simp (config := {decide := true}) [CallSite.arguments, address, move, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_advance]
  have reg (r : Crypto.RISCV64.Reg) : (entered site base s).reg r =
      ((execute site.arguments s).put 1#5 (base + BitVec.ofNat 64 (site.offset + 4))).reg r := rfl
  constructor <;> first | exact p.memory | rfl |
    (rw [reg, reg_put]; simp (config := {decide := true}) [p.first,p.second,p.third,p.work,
      p.point,p.stack,fixed.1,fixed.2])

theorem entered_operands {l : Layout} {i : Phase} {t : CPU} {s : CPU} {base : Addr}
    (live : 0 < i.remaining) (args : Entered (site i live) base s t)
    (work : s.reg 19#5 = l.work.base) (point : s.reg 20#5 = l.point) :
    i.Operands l (t.reg 10#5) (t.reg 11#5) (t.reg 12#5) := by
  rw [args.first,args.second,args.third]
  cases i <;> try exact False.elim ((Nat.lt_irrefl 0) live)
  all_goals
    simp only [site,CallSite.first,CallSite.second,CallSite.third,Phase.Operands,work]
    exact ⟨rfl,by first | rfl | exact ⟨rfl,rfl⟩ | exact ⟨rfl,point⟩⟩

#print axioms entered_effect
#print axioms entered_operands

end Crypto.BlsHashToG2Point.RISCV64.Stages
