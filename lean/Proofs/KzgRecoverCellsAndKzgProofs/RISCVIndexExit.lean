import Proofs.KzgRecoverCellsAndKzgProofs.RISCVIndexDecision

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations reservedStack frameSlotAddress savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

def returned (t : CPU) := execute (leave .recover) t
def returnLog (t : CPU) := observations (leave .recover) t

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU}

abbrev NoOutput := Stopped

theorem Invalid.done (h : Invalid c l v s t) :
    NoOutput s (returned t) v := by
  have mem : t.mem = stackMemory s := h.saved
  obtain ⟨rc,stk,ret,memory,regs⟩ := leave_effect .recover t
  have fb : t.reg 2 + BitVec.ofNat 64 (locals .recover) = s.reg 2 - 112#64 := by
    rw [h.kept.stack]
    change s.reg 2 - 128#64 + 16#64 = _
    bv_omega
  rw [fb,mem] at ret
  have back : (stack s).body + BitVec.ofNat 64 (locals .recover + 112) = s.reg 2 :=
    BitVec.sub_add_cancel (s.reg 2) 128#64
  rw [h.kept.stack,back] at stk
  have sp2 : t.reg 2#5 = reservedStack s (locals .recover) := h.kept.stack
  simp only [frameSlotAddress,mem,sp2] at regs
  refine ⟨?_,stk,ret,?_,regs⟩
  · change reference v = ((execute (leave .recover) t).reg 10,none)
    rw [rc,h.status,h.ref]
  · unfold returned
    rw [memory]
    exact h.kept.outside

theorem Invalid.path (h : Invalid c l v s t) (grant : Allowed c .restore t) :
    Path c t (returnLog t) (returned t) := by
  exact step .restore h.pc h.image grant

theorem Invalid.trace (h : Invalid c l v s t) (k : Invalid c l v u w)
    (stk : s.reg 2 = u.reg 2) :
    returnLog t = returnLog w := by
  have eq : stack s = stack u := by simp only [stack,stk]
  have sp := h.kept.stack.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans k.kept.stack.symm)
  have pc := h.pc.trans k.pc.symm
  have logs := ExitTrace.return_events _ _ pc sp
  rw [log,log] at logs
  exact logs

theorem returnCost (t : CPU) : (returnLog t).length = 15 := rfl

#print axioms Invalid.done
#print axioms Invalid.path
#print axioms Invalid.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
