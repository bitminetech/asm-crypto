import Proofs.BlsSkToPk.X86Args
import Proofs.BlsSkToPk.Place

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsSkToPk.X86_64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg (copyRegion)

def prepared (s : Cpu) := execute mulArgs (oneDone (generatorDone s))

structure Prepared (base : BitVec 64) (s t : Cpu) : Prop where
  pc : t.rip = base + 306#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  point : t.regs.get .rdi = s.regs.get .rsp + 32#64
  scalar : t.regs.get .rsi = s.regs.get .rsp
  result : t.regs.get .rdx = s.regs.get .rsp + 176#64
  memory : (byteView t.mem) = install (byteView s.mem) (s.regs.get .rsp + 32#64) (base + 39320#64) (base + 38888#64)
  live : t.ms = none

theorem prepare (s : Cpu) (base : BitVec 64) (live : s.ms = none)
    (site : s.rip = base + 44#64)
    (c : Placement (s.regs.get .rsp) (base + 39320#64) (base + 38888#64)) :
    Prepared base s (prepared s) := by
  have h := c.part 32 96 (by decide) (by decide)
  have j := c.part 128 144 (by decide) (by decide)
  obtain ⟨m,st,l,next,kept⟩ := generator_done s base live site c.generator h.1
    (fun p hit => c.awayGenerator p ⟨h.2 p hit.2,hit.1⟩)
  obtain ⟨m',st',l',next',kept'⟩ := one_done (generatorDone s) base l next c.oneValid
    (by rw [st]; exact j.1)
    (by rw [st]; exact fun p hit => c.awayOne p ⟨j.2 p hit.1,hit.2⟩)
  obtain ⟨point,scalar,result,saved,mem,stack,last,ok⟩ :=
    mulArgs_effect (oneDone (generatorDone s)) l'
  have stack' := st'.trans st
  rw [next',BitVec.add_assoc] at last
  rw [stack'] at point scalar result
  unfold prepared
  refine ⟨last,stack.trans stack',saved.trans (kept'.trans kept),point,scalar,result,?_,ok⟩
  rw [mem,m',m,st]
  simp only [install,BitVec.add_assoc]
  <;> rfl

end Crypto.BlsSkToPk.X86_64
