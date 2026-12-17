import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVChildStack
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region Address)

variable {s u v : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {c : CallSite}

structure Launch (s v u : CPU) (c : CallSite) (base : Address) : Prop where
  atSite : AtCall base c v
  frame : ChildStack s u
  pc : u.pc = c.target base
  link : u.reg 1#5 = c.link base
  first : u.reg 10#5 = v.reg 10#5
  second : u.reg 11#5 = v.reg 11#5
  third : u.reg 12#5 = v.reg 12#5
  sp : u.reg 2#5 = v.reg 2#5
  memory : u.mem = v.mem
  gp : u.reg 3#5 = v.reg 3#5
  tp : u.reg 4#5 = v.reg 4#5
  saved0 : u.reg 9#5 = v.reg 9#5
  saved1 : u.reg 18#5 = v.reg 18#5
  saved2 : u.reg 19#5 = v.reg 19#5
  saved3 : u.reg 20#5 = v.reg 20#5
  saved4 : u.reg 21#5 = v.reg 21#5
  saved5 : u.reg 22#5 = v.reg 22#5
  saved6 : u.reg 23#5 = v.reg 23#5
  saved7 : u.reg 24#5 = v.reg 24#5
  saved8 : u.reg 25#5 = v.reg 25#5
  saved9 : u.reg 26#5 = v.reg 26#5

theorem AtCall.launch (pos : AtCall base c v) (a : EntryData s b q fixed)
    (frame : v.reg 2#5 = s.reg 2#5 - 112#64) :
    Launch s v (c.child v) c base := by
  obtain ⟨pc,link,sp,x,y,z,mem⟩ := c.effect base v pos
  refine ⟨pos,a.child_stack (sp.trans frame),pc,link,x,y,z,sp,mem,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [CallSite.child,Crypto.BlsG1Mul.Standard.RISCV64.linkedCall,
    Crypto.X25519.Invert.RISCV64.execute,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.put,CPU.reg,CPU.advance]

namespace Launch
variable (h : Launch s v u c base)
include h

theorem stable (_a : EntryData s b q fixed) (_ready : b.Ready q) :
    b.Stable q v.mem u.mem := by
  rw [h.memory]
  exact ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

#print axioms stable
end Launch
#print axioms AtCall.launch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
