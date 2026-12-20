import Proofs.BlsFastAggregateVerifyCached.RISCVPublish

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.RISCV64 (keyStart copy_prefix_memory copy_prefix_registers CopyPrefixRegisters)
open Crypto.BlsFp12Conjugate (copyWords)

open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
theorem copy_steady {p : Bool} {s t : CPU} {n : Nat}
    (k : CopyPrefixRegisters p s t n) : Steady s t := by
  constructor <;> apply k.frame <;> decide

def keyMove (s : CPU) := copyPrefix (execute keyStart s) 6

theorem key_move (s : CPU) (b : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6) :
    let t := keyMove s
    Steady s t ∧ t.mem = copyWords s.mem (s.reg 26#5+8#64) (s.reg 25#5) 6 ∧
      t.pc = s.pc+28#64 ∧ t.reg 27#5 = s.reg 10#5 := by
  let u := execute keyStart s
  obtain ⟨h,m,pc,source,target,count,status⟩ := key_head s
  have z : Buffers (u.reg 30#5) (u.reg 29#5) 6 := by rw [target,source]; exact b
  have k := copy_prefix_registers false u count 6 (by decide)
  have mem : (copyPrefix u 6).mem = copyWords u.mem (u.reg 30#5) (u.reg 29#5) 6 :=
    copy_prefix_memory false u count z.target z.source z.apart 6 (by decide)
  refine ⟨h.trans (copy_steady k),?_,?_,(k.frame 27#5 (by decide) (by decide) (by decide) (by decide)).trans status⟩
  · rw [keyMove,mem,m,target,source]
  · rw [keyMove,k.pc,pc,BitVec.add_assoc]
    rfl

def pointMove (s : CPU) := copyPrefix (execute pointStart s) 12

theorem point_move (s : CPU) (b : Buffers (s.reg 26#5+56#64) (s.reg 2#5 + 144#64) 12) :
    let t := pointMove s
    Steady s t ∧ t.mem = copyWords s.mem (s.reg 26#5+56#64) (s.reg 2#5 + 144#64) 12 ∧
      t.pc = s.pc+28#64 ∧ t.reg 27#5 = s.reg 27#5 := by
  let u := execute pointStart s
  obtain ⟨h,m,pc,source,target,count,status⟩ := point_head s
  have z : Buffers (u.reg 30#5) (u.reg 29#5) 12 := by rw [target,source]; exact b
  have k := copy_prefix_registers true u count 12 (by decide)
  have mem : (copyPrefix u 12).mem = copyWords u.mem (u.reg 30#5) (u.reg 29#5) 12 :=
    copy_prefix_memory true u count z.target z.source z.apart 12 (by decide)
  refine ⟨h.trans (copy_steady k),?_,?_,(k.frame 27#5 (by decide) (by decide) (by decide) (by decide)).trans status⟩
  · rw [pointMove,mem,m,target,source]
  · rw [pointMove,k.pc,pc,BitVec.add_assoc]
    rfl

#print axioms copy_steady
#print axioms key_move
#print axioms point_move

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish
