import Proofs.KzgFk20.RISCVPadState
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

theorem decrement (hj : j < 6) : word (6-j) - 1#64 = word (6-(j+1)) := by
  convert word_prev (6-(j+1)) using 3
  omega

def advance (off j size : Nat) := if j+1 = 6 then off+size else off

theorem next_pc (o : CPU) (off size j : Nat) (hj : j < 6) :
    (if word (6-j) - 1#64 ≠ 0#64 then o.pc + word off else o.pc + word off + word size) =
      o.pc + word (advance off j size) := by
  unfold advance
  interval_cases j <;> simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem AtWord.copy (h : AtWord o c s i j off) (axis : i = 0 ∨ i = 6)
    (hj : j < 6) :
    AtWord o c (execute copyX s) i (j+1) (advance off j 18) := by
  obtain ⟨⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,d,mem,x,y,cnt,pc⟩ := copyX_effect s
  refine ⟨h.kept.trans ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,?_,?_,d.trans h.dest,?_,?_,?_⟩
  · rw [mem,h.mem,h.dst,h.src (by omega),c.copy i j axis hj]
  · rw [pc,h.count,h.pc]
    exact next_pc _ _ 18 _ hj
  · intro lo;rw [x,h.src lo,c.src_next]
  · rw [y,h.dst,c.dst_next,Nat.add_assoc]
  · rw [cnt,h.count,decrement hj]

theorem AtWord.zero (h : AtWord o c s 12 j off)
    (hj : j < 6) :
    AtWord o c (execute zeroZ s) 12 (j+1) (advance off j 12) := by
  obtain ⟨⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,d,mem,x,y,cnt,pc⟩ := zeroZ_effect s
  refine ⟨h.kept.trans ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩,?_,?_,d.trans h.dest,?_,?_,?_⟩
  · rw [mem,h.mem,h.dst,c.clear j]
  · rw [pc,h.count,h.pc]
    exact next_pc _ _ 12 _ hj
  · intro bad;omega
  · rw [y,h.dst,c.dst_next,Nat.add_assoc]
  · rw [cnt,h.count,decrement hj]


end Crypto.Kzg.Fk20.RISCV64
