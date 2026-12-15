import Proofs.BlsG2Add.X86SelectCode
import Proofs.BlsG2Add.Selection

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def maskOps (d : GPR) : List Instr := [setZero d,extendZero d,negateMask d]

private theorem set_state (s : Cpu) (d : GPR) (live : s.ms = none) :
    step (setZero d) s = (s.setRip (s.rip+4#64)).setReg .b d (if s.flags.zf then 1#64 else 0#64) false := by
  simp [setZero,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,Cpu.writeOperand,Cc.eval,Cpu.setRip,Cpu.setReg]

private theorem extend_state (s : Cpu) (d : GPR) (live : s.ms = none) :
    step (extendZero d) s = (s.setRip (s.rip+4#64)).setReg .q d (s.regs.get d &&& 255#64) false := by
  simp [extendZero,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,Cpu.readOperand,Cpu.getReg,
    Value.zext,Value.trunc,Size.mask,Cpu.setRip,Cpu.setReg,BitVec.and_assoc]

private theorem negate_state (s : Cpu) (d : GPR) (live : s.ms = none) :
    step (negateMask d) s =
      ((s.setRip (s.rip+3#64)).setReg .q d (-s.regs.get d) false).setFlags (Flags.neg .q (s.regs.get d) s.flags) := by
  simp [negateMask,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Value.trunc_q,Flags.subResult,BitVec.zero_sub,Cpu.setReg,Cpu.setRip,Cpu.setFlags]

private theorem low_byte (old : Val) (flag : Bool) :
    ((old &&& ~~~255#64) ||| ((if flag then 1#64 else 0#64) &&& 255#64)) &&& 255#64 =
      (if flag then 1#64 else 0#64) := by
  rw [BitVec.and_or_distrib_right,BitVec.and_assoc,
    show (~~~255#64) &&& 255#64 = 0#64 by decide,BitVec.and_zero,BitVec.zero_or]
  cases flag <;> decide

theorem mask_value (s : Cpu) (d : GPR) (live : s.ms = none) :
    let t := execute (maskOps d) s
    t.regs.get d = mask s.flags.zf ∧ t.mem = s.mem ∧ t.rip = s.rip + 11#64 ∧ t.ms = none := by
  let one := step (setZero d) s
  let two := step (extendZero d) one
  have a : one = _ := set_state s d live
  have b : two = _ := extend_state one d (by rw [a]; exact live)
  have c := negate_state two d (by rw [b,a]; exact live)
  let out := step (negateMask d) two
  change out.regs.get d = _ ∧ out.mem = s.mem ∧ out.rip = s.rip + 11#64 ∧ out.ms = none
  dsimp only [out]
  rw [c,b,a]
  simp [Cpu.setReg,Cpu.setRip,Cpu.setFlags,Regs.get_set_same,Value.writeView,Value.trunc,Size.mask,← (show ~~~255#64 = 18446744073709551360#64 by decide),low_byte,live,BitVec.add_assoc]
  change -(((s.regs.get d &&& ~~~255#64) |||
    ((if s.flags.zf then 1#64 else 0#64) &&& 255#64)) &&& 255#64) = mask s.flags.zf
  rw [low_byte]
  cases s.flags.zf <;> decide

theorem mask_keeps (s : Cpu) (d r : GPR) (live : s.ms = none) (other : r ≠ d) :
    (execute (maskOps d) s).regs.get r = s.regs.get r := by
  let one := step (setZero d) s
  let two := step (extendZero d) one
  have a : one = _ := set_state s d live
  have b : two = _ := extend_state one d (by rw [a]; exact live)
  have c := negate_state two d (by rw [b,a]; exact live)
  change (step (negateMask d) two).regs.get r = _
  rw [c,b,a]
  simp [Cpu.setReg,Cpu.setRip,Cpu.setFlags,Regs.get_set_ne,Ne.symm other,other]

theorem mask_public {s t : Cpu} (d : GPR) (loc : s.rip = t.rip) (sLive : s.ms = none) (tLive : t.ms = none) :
    wrapperEvents (maskOps d) s = wrapperEvents (maskOps d) t := by
  have view (u : Cpu) (live : u.ms = none) : wrapperEvents (maskOps d) u =
      [(u.rip,setZero d,[]),(u.rip+4#64,extendZero d,[]),(u.rip+8#64,negateMask d,[])] := by
    let one := step (setZero d) u
    let two := step (extendZero d) one
    have a : one = _ := set_state u d live
    have b : two = _ := extend_state one d (by rw [a]; exact live)
    change (u.rip,setZero d,[]) :: (one.rip,extendZero d,[]) :: [(two.rip,negateMask d,[])] = _
    rw [b,a]
    simp [Cpu.setReg,Cpu.setRip,BitVec.add_assoc]
  rw [view s sLive,view t tLive,loc]

end Crypto.BlsG2Add.X86_64
