import Proofs.KzgFk20.RISCVPadAccess
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

variable {d : Pad}

structure SamePad (o u : CPU) (c d : Pad) : Prop where
  pc : o.pc = u.pc
  src : c.src = d.src
  dst : c.dest = d.dest

theorem AtWord.copy_trace (x : AtWord o c s i j off) (y : AtWord u d t i j off) (p : SamePad o u c d)
    (axis : i = 0 ∨ i = 6)  :
    observations copyX s = observations copyX t ∧ (observations copyX s).length = 6 := by
  have pc : s.pc = t.pc := by rw [x.pc,y.pc,p.pc]
  have src : s.reg 29#5 = t.reg 29#5 := by
    rw [x.src (by omega),y.src (by omega)]
    simp only [Pad.source,p.src]
  have dst : s.reg 30#5 = t.reg 30#5 := by
    rw [x.dst,y.dst,Pad.target,Pad.target,p.dst]
  exact copyX_public pc src dst

theorem AtWord.clear_trace (x : AtWord o c s 12 j off) (y : AtWord u d t 12 j off) (p : SamePad o u c d)
     :
    observations zeroZ s = observations zeroZ t ∧ (observations zeroZ s).length = 4 := by
  have pc : s.pc = t.pc := by rw [x.pc,y.pc,p.pc]
  have dst : s.reg 30#5 = t.reg 30#5 := by
    rw [x.dst,y.dst,Pad.target,Pad.target,p.dst]
  exact zeroZ_public pc dst

end Crypto.Kzg.Fk20.RISCV64
