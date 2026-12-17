import Proofs.KzgFk20.X86PadState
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

theorem AtWord.copy (h : AtWord o c s i j off) (axis : i = 0 ∨ i = 6)
    (hj : j < 6) (len : Nat) :
    AtWord o c (execute (copyWord (word (8*j)) len) s) i (j+1) (off+(len+len)) := by
  have x := h.src (by omega)
  have y := h.dst (by omega)
  have dst : s.regs.get .rdx + word (8*j) = c.target (i+j) := by
    rw [y,Pad.target,Pad.target,wordAt,wordAt,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
  rw [copyWord_effect s _ _ h.kept.live]
  refine ⟨h.kept.trans ?_,?_,?_,?_,?_,?_,by intro bad;omega,by intro bad;omega⟩
  · constructor <;> simp (config := {decide := true}) [Regs.get_set_ne,h.kept.live]
  · simp only [byteView_write64,byteView_read64,h.mem,dst,x]
    exact c.copy i j axis hj
  · simp only [h.pc,word,BitVec.ofNat_add,BitVec.add_assoc]
  · simp (config := {decide := true}) [Regs.get_set_ne,h.dest]
  · intro _
    simp (config := {decide := true}) [Regs.get_set_ne,x]
  · intro _
    simp (config := {decide := true}) [Regs.get_set_ne,y]

theorem AtWord.zeros (h : AtWord o c s 12 j off) :
    AtWord o c (execute zeroWord s) 12 (j+1) (off+7) := by
  have x := h.clear rfl
  rw [zeroWord_effect s h.kept.live (h.zero rfl)]
  refine ⟨h.kept.trans ?_,?_,?_,?_,by intro bad;omega,by intro bad;omega,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [Regs.get_set_ne,h.kept.live]
  · simp only [byteView_write64,h.mem,x]
    exact c.clear j
  · simp only [h.pc,word,BitVec.ofNat_add,BitVec.add_assoc]
  · simp (config := {decide := true}) [Regs.get_set_ne,h.dest]
  · intro _
    simp (config := {decide := true}) [Regs.get_set_ne,h.zero rfl]
  · intro _
    simp (config := {decide := true}) [x,c.dst_next,Nat.add_assoc]

end Crypto.Kzg.Fk20.X86_64
