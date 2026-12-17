import Proofs.KzgFk20.RISCVPadCopy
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

structure PadEntry (o : CPU) (c : Pad) : Prop where
  mem : o.mem = c.mem
  dest : o.reg 23#5 * 144#64 + o.reg 22#5 = c.dest
  src : o.pc + 4178#64 = c.src

structure PadKept (o s : CPU) : Prop where
  r0 : s.reg 2#5 = o.reg 2#5
  r1 : s.reg 8#5 = o.reg 8#5
  r2 : s.reg 9#5 = o.reg 9#5
  r3 : s.reg 18#5 = o.reg 18#5
  r4 : s.reg 19#5 = o.reg 19#5
  r5 : s.reg 20#5 = o.reg 20#5
  r6 : s.reg 21#5 = o.reg 21#5
  r7 : s.reg 22#5 = o.reg 22#5
  r8 : s.reg 23#5 = o.reg 23#5
  r9 : s.reg 25#5 = o.reg 25#5
  r10 : s.reg 26#5 = o.reg 26#5
  r11 : s.reg 27#5 = o.reg 27#5

theorem PadKept.trans (a : PadKept o s) (b : PadKept s t) : PadKept o t :=
  ⟨b.r0.trans a.r0,b.r1.trans a.r1,b.r2.trans a.r2,b.r3.trans a.r3,b.r4.trans a.r4,b.r5.trans a.r5,b.r6.trans a.r6,b.r7.trans a.r7,b.r8.trans a.r8,b.r9.trans a.r9,b.r10.trans a.r10,b.r11.trans a.r11⟩

structure AtWord (o : CPU) (c : Pad) (s : CPU) (i j off : Nat) : Prop where
  kept : PadKept o s
  mem : s.mem = c.after (i+j)
  pc : s.pc = o.pc + word off
  dest : s.reg 14#5 = c.dest
  src : i < 12 → s.reg 29#5 = c.source j
  dst : s.reg 30#5 = c.target (i+j)
  count : s.reg 7#5 = word (6-j)

theorem padX_ready (h : PadEntry o c) :
    AtWord o c (execute padX o) 0 0 26 := by
  obtain ⟨⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,mem,pc,d,y,x,cnt⟩ := padX_effect o
  refine ⟨⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [mem,h.mem];try rfl
  · rw [pc];try rfl
  · exact d.trans h.dest
  · intro _;rw [x];simpa [Pad.source,wordAt,word] using h.src
  · rw [y,h.dest];simp [Pad.target,wordAt]
  · exact cnt

theorem padY_ready (h : PadEntry o c) (a : AtWord o c s 0 6 44) :
    AtWord o c (execute padY s) 6 0 62 := by
  obtain ⟨⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,mem,pc,d,y,x,cnt⟩ := padY_effect s
  refine ⟨a.kept.trans ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [mem,a.mem];try rfl
  · rw [pc,a.pc,BitVec.add_assoc];try rfl
  · exact d.trans a.dest
  · intro _;rw [x,a.pc,BitVec.add_assoc];simpa [Pad.source,wordAt,word] using h.src
  · rw [y,a.dest];simp [Pad.target,wordAt]
  · exact cnt

theorem padZ_ready (h : PadEntry o c) (a : AtWord o c s 6 6 80) :
    AtWord o c (execute padZ s) 12 0 86 := by
  obtain ⟨⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,mem,pc,d,y,x,cnt⟩ := padZ_effect s
  refine ⟨a.kept.trans ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [mem,a.mem];try rfl
  · rw [pc,a.pc,BitVec.add_assoc];try rfl
  · exact d.trans a.dest
  · intro bad;omega
  · rw [y,a.dest];simp [Pad.target,wordAt]
  · exact cnt

end Crypto.Kzg.Fk20.RISCV64
