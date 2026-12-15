import Proofs.BlsAggregateKeys.RISCVEmpty
import Proofs.BlsAggregateKeys.RISCVStart

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix copyWord)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

def writing (s : CPU) := execute commitArgs s
def written (s : CPU) := copyPrefix (writing s) 18
def committed (s : CPU) := execute success (written s)

theorem commit_effect (s : CPU)
    (d : (copiedRegion (s.reg 18) 18).Valid) (r : (copiedRegion (s.reg 2) 18).Valid)
    (sep : (copiedRegion (s.reg 18) 18).Disjoint (copiedRegion (s.reg 2) 18)) :
    let t := committed s
    t.reg 10 = 0#64 ∧ t.mem = copyWords s.mem (s.reg 18) (s.reg 2) 18 ∧
    t.reg 2 = s.reg 2 ∧ t.pc = s.pc + 26#64 := by
  obtain ⟨src,dst,m,sp,pc,num,_⟩ := output_start s
  have count : (writing s).reg 7#5 = BitVec.ofNat 64 (limbs true) := num
  have dv : (targetBlock true (writing s)).Valid := by unfold targetBlock writing;rw [dst];exact d
  have rv : (sourceBlock true (writing s)).Valid := by unfold sourceBlock writing;rw [src];exact r
  have away : (targetBlock true (writing s)).Disjoint (sourceBlock true (writing s)) := by
    unfold targetBlock sourceBlock writing;rw [dst,src];exact sep
  have g := copy_prefix_registers true (writing s) count 18 (by decide)
  have memory := copy_prefix_memory true (writing s) count dv rv away 18 (by decide)
  obtain ⟨ret,stack,mem,next⟩ := success_effect (written s)
  refine ⟨ret,mem.trans ?_,stack.trans ((g.frame 2 (by decide) (by decide) (by decide) (by decide)).trans sp),?_⟩
  · rw [written,memory]
    have word : copyWord (writing s) = (fun i => s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * i))) := by
      funext i
      rw [copyWord,writing,m,src];rfl
    rw [word,writing,m,dst];rfl
  · rw [committed,next,written,g.pc,if_neg (by decide : ¬ 18 < limbs true),writing,pc,
      BitVec.add_assoc,BitVec.add_assoc]
    rfl

end Crypto.BlsAggregateKeys.RISCV64
