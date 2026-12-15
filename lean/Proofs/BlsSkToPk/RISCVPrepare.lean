import Proofs.BlsSkToPk.RISCVArgs
import Proofs.BlsSkToPk.Place

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)

def prepared (s : CPU) := execute mulArgs (oneDone (generatorDone s))

structure Prepared (base : BitVec 64) (s t : CPU) : Prop where
  pc : t.pc = base + 118#64
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 18#5 = s.reg 18#5
  point : t.reg 10#5 = s.reg 2#5 + 32#64
  scalar : t.reg 11#5 = s.reg 2#5
  result : t.reg 12#5 = s.reg 2#5 + 176#64
  memory : t.mem = install s.mem (s.reg 2#5 + 32#64) (base + 25648#64) (base + 25216#64)


theorem prepare (s : CPU) (base : BitVec 64)
    (site : s.pc = base + 42#64)
    (c : Placement (s.reg 2#5) (base + 25648#64) (base + 25216#64)) :
    Prepared base s (prepared s) := by
  have h := c.part 32 96 (by decide) (by decide)
  have j := c.part 128 48 (by decide) (by decide)
  obtain ⟨m,st,next,kept⟩ := generator_done s base site c.generator h.1
    (fun p hit => c.awayGenerator p ⟨h.2 p hit.1,hit.2⟩)
  obtain ⟨m',st',next',kept'⟩ := one_done (generatorDone s) base next c.oneValid
    (by rw [st]; exact j.1)
    (by rw [st]; exact fun p hit => c.awayOne p ⟨j.2 p hit.1,hit.2⟩)
  obtain ⟨point,scalar,result,saved,mem,stack,last⟩ :=
    mulArgs_effect (oneDone (generatorDone s))
  have stack' := st'.trans st
  rw [next',BitVec.add_assoc] at last
  rw [stack'] at point scalar result
  unfold prepared
  refine ⟨last,stack.trans stack',saved.trans (kept'.trans kept),point,scalar,result,?_⟩
  rw [mem,m',m,st]
  simp only [install,BitVec.add_assoc]
  <;> rfl

end Crypto.BlsSkToPk.RISCV64
