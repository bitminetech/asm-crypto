import Proofs.BlsFastAggregateVerifyCached.RISCVSetup

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Reg Addr reg_put reg_advance pc_put pc_advance reg_zero)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

structure Working (s t : CPU) (ptr : Addr) : Prop where
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  stack : t.reg 2#5 = s.reg 2#5
  key : t.reg 9#5 = s.reg 9#5
  cursor : t.reg 18#5 = ptr
  cache : t.reg 19#5 = s.reg 19#5
  message : t.reg 20#5 = s.reg 20#5
  signature : t.reg 21#5 = s.reg 21#5
  work : t.reg 22#5 = s.reg 22#5
  output : t.reg 23#5 = s.reg 23#5
  remaining : t.reg 24#5 = s.reg 24#5

theorem Working.trans {s t u : CPU} {p : Addr} (h : Working s t p)
    (g : Working t u (t.reg 18#5)) : Working s u p :=
  ⟨g.gp.trans h.gp,g.tp.trans h.tp,g.stack.trans h.stack,g.key.trans h.key,
    g.cursor.trans h.cursor,g.cache.trans h.cache,g.message.trans h.message,
    g.signature.trans h.signature,g.work.trans h.work,g.output.trans h.output,
    g.remaining.trans h.remaining⟩

structure Started (s t : CPU) (p dest delta : Addr) : Prop extends Working s t p where
  ptr : t.reg 30#5 = s.reg 2#5 + dest
  mem : t.mem = s.mem
  pc : t.pc = s.pc + delta
  count : t.reg 7#5 = 6#64

theorem startX_effect (s : CPU) :
    let t := execute startX s
    Started s t (s.reg 11#5 + s.reg 5#5) 0#64 20#64 ∧ t.reg 29#5 = s.pc + 16822#64 := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · constructor <;>
      simp (config := {decide := true}) [startX,firstKey,scalar,execute,Op.step,
        Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,
        pc_put,pc_advance,BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [startX,firstKey,scalar,execute,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,
    pc_put,pc_advance,BitVec.add_assoc]

theorem startY_effect (s : CPU) :
    let t := execute startY s
    Started s t (s.reg 18#5) 48#64 18#64 ∧ t.reg 29#5 = s.pc + 16784#64 := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · constructor <;>
      simp (config := {decide := true}) [startY,scalar,execute,Op.step,
        Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,
        BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [startY,scalar,execute,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,
    pc_put,pc_advance,BitVec.add_assoc]

theorem startZ_effect (s : CPU) :
    let t := execute startZ s
    Started s t (s.reg 18#5) 96#64 6#64 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;>
      simp (config := {decide := true}) [startZ,scalar,execute,Op.step,
        Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance
        ]
  all_goals simp (config := {decide := true}) [startZ,scalar,execute,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,
    pc_put,pc_advance,BitVec.add_assoc]

#print axioms Working.trans
#print axioms startX_effect
#print axioms startY_effect
#print axioms startZ_effect

end Crypto.BlsFastAggregateVerifyCached.RISCV64
