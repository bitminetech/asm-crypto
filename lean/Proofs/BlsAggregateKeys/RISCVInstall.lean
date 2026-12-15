import Proofs.BlsAggregateKeys.RISCVCommit
import Proofs.BlsAggregateKeys.Memory

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix copyWord)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def initX (s : CPU) := copyPrefix (execute setX s) 6

theorem initX_effect (s : CPU)
    (sv : (copiedRegion (s.pc+24164#64) 6).Valid)
    (dv : (copiedRegion (s.reg 2#5+0#64) 6).Valid)
    (sep : (copiedRegion (s.reg 2#5+0#64) 6).Disjoint (copiedRegion (s.pc+24164#64) 6)) :
    let t := initX s
    t.mem = copyWords s.mem (s.reg 2#5+0#64) (s.pc+24164#64) 6 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 36#64 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 + s.reg 9#5 ∧ t.reg 20#5 = s.reg 20#5 := by
  obtain ⟨src,dst,m,sp,pc,num,out,key,rem⟩ := first_start s
  have g := copy_prefix_registers false (execute setX s) num 6 (by decide)
  have memory := copy_prefix_memory false (execute setX s) num
    (by unfold targetBlock;rw [dst];exact dv) (by unfold sourceBlock;rw [src];exact sv)
    (by unfold targetBlock sourceBlock;rw [src,dst];exact sep) 6 (by decide)
  refine ⟨?_,(g.frame 2 (by decide) (by decide) (by decide) (by decide)).trans sp,?_,
    (g.frame 18 (by decide) (by decide) (by decide) (by decide)).trans out,
    (g.frame 19 (by decide) (by decide) (by decide) (by decide)).trans key,
    (g.frame 20 (by decide) (by decide) (by decide) (by decide)).trans rem⟩
  · have word : copyWord (execute setX s) = (fun i => s.mem.read64 (s.pc+24164#64 + BitVec.ofNat 64 (8 * i))) := by
      funext i;rw [copyWord,m,src]
    rw [initX,memory,word,m,dst];rfl
  · rw [initX,g.pc,if_neg (by decide : ¬6 < limbs false),pc,BitVec.add_assoc];rfl

def initY (s : CPU) := copyPrefix (execute setY s) 6

theorem initY_effect (s : CPU)
    (sv : (copiedRegion (s.pc+24128#64) 6).Valid)
    (dv : (copiedRegion (s.reg 2#5+48#64) 6).Valid)
    (sep : (copiedRegion (s.reg 2#5+48#64) 6).Disjoint (copiedRegion (s.pc+24128#64) 6)) :
    let t := initY s
    t.mem = copyWords s.mem (s.reg 2#5+48#64) (s.pc+24128#64) 6 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 36#64 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 := by
  obtain ⟨src,dst,m,sp,pc,num,out,key,rem⟩ := second_start s
  have g := copy_prefix_registers false (execute setY s) num 6 (by decide)
  have memory := copy_prefix_memory false (execute setY s) num
    (by unfold targetBlock;rw [dst];exact dv) (by unfold sourceBlock;rw [src];exact sv)
    (by unfold targetBlock sourceBlock;rw [src,dst];exact sep) 6 (by decide)
  refine ⟨?_,(g.frame 2 (by decide) (by decide) (by decide) (by decide)).trans sp,?_,
    (g.frame 18 (by decide) (by decide) (by decide) (by decide)).trans out,
    (g.frame 19 (by decide) (by decide) (by decide) (by decide)).trans key,
    (g.frame 20 (by decide) (by decide) (by decide) (by decide)).trans rem⟩
  · have word : copyWord (execute setY s) = (fun i => s.mem.read64 (s.pc+24128#64 + BitVec.ofNat 64 (8 * i))) := by
      funext i;rw [copyWord,m,src]
    rw [initY,memory,word,m,dst];rfl
  · rw [initY,g.pc,if_neg (by decide : ¬6 < limbs false),pc,BitVec.add_assoc];rfl

end Crypto.BlsAggregateKeys.RISCV64
