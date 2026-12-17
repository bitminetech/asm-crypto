import Proofs.KzgFk20.X86PadAccess
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

variable {d : Pad} {auth : Authority}

structure SamePad (o u : Cpu) (c d : Pad) : Prop where
  pc : o.rip = u.rip
  src : c.src = d.src
  dst : c.dest = d.dest

theorem AtWord.copy_trace (x : AtWord o c s i j off) (y : AtWord u d t i j off) (p : SamePad o u c d)
    (axis : i = 0 ∨ i = 6) (n : Nat) :
    parentTrace (copyWord (word (8*j)) n) s = parentTrace (copyWord (word (8*j)) n) t ∧ (parentTrace (copyWord (word (8*j)) n) s).length = 2 := by
  have pc : s.rip = t.rip := by rw [x.pc,y.pc,p.pc]
  have src : s.regs.get .rcx = t.regs.get .rcx := by
    rw [x.src (by omega),y.src (by omega)]
    simp only [Pad.source,p.src]
  have dst : s.regs.get .rdx = t.regs.get .rdx := by
    rw [x.dst (by omega),y.dst (by omega),Pad.target,Pad.target,p.dst]
  exact copyWord_public pc x.kept.live y.kept.live src dst _ n

theorem AtWord.clear_trace (x : AtWord o c s 12 j off) (y : AtWord u d t 12 j off) (p : SamePad o u c d)
     :
    parentTrace zeroWord s = parentTrace zeroWord t ∧ (parentTrace zeroWord s).length = 2 := by
  have pc : s.rip = t.rip := by rw [x.pc,y.pc,p.pc]
  have dst : s.regs.get .rcx = t.regs.get .rcx := by
    rw [x.clear rfl,y.clear rfl,Pad.target,Pad.target,p.dst]
  exact zeroWord_public pc x.kept.live y.kept.live dst

end Crypto.Kzg.Fk20.X86_64
