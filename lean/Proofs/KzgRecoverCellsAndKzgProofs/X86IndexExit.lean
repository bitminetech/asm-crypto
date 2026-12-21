import Proofs.KzgRecoverCellsAndKzgProofs.X86IndexDecision

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

def returned (t : Cpu) := execute (leave .recover) t
def returnLog (t : Cpu) := rangeEvents (leave .recover) t

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu}

abbrev NoOutput := Stopped

theorem Invalid.done (h : Invalid c l v s t) (e : Entry l v s) :
    NoOutput s (returned t) v := by
  have fb : t.regs.get .rsp + locals .recover = s.regs.get .rsp - 48#64 := by
    rw [h.kept.stack]
    change s.regs.get .rsp - 88#64 + 40#64 = _
    bv_omega
  have link := h.saved.1.trans (savedLink s)
  have saved := fun i => (h.saved.2 i).trans (savedWord s i)
  obtain ⟨rc,live,_,stk,ret,memory,regs⟩ := leave_effect .recover t h.kept.live
    (by rw [fb,BitVec.sub_add_cancel,link]; exact e.link)
  rw [fb] at stk
  rw [fb,BitVec.sub_add_cancel,link] at ret
  rw [fb] at regs
  refine ⟨?_,live,stk.trans (by bv_omega),ret,?_,fun i => (regs i).trans (saved i)⟩
  · change reference v = ((execute (leave .recover) t).regs.get .rax,none)
    rw [rc,h.status,h.ref]
  · unfold returned
    rw [memory]
    exact h.kept.outside

theorem Invalid.path (h : Invalid c l v s t) (grant : Allowed c .restore t) :
    Path c t (returnLog t) (returned t) := by
  exact step .restore h.pc h.image grant

theorem Invalid.trace (h : Invalid c l v s t) (k : Invalid c l v u w)
    (stk : s.regs.get .rsp = u.regs.get .rsp) :
    returnLog t = returnLog w := by
  have eq : stack s = stack u := by simp only [stack,stk]
  have sp := h.kept.stack.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans k.kept.stack.symm)
  have pc := h.pc.trans k.pc.symm
  rw [returnLog,returnLog,ExitTrace.return_events _ h.kept.live,
    ExitTrace.return_events _ k.kept.live,pc,sp]

theorem returnCost (t : Cpu) : (returnLog t).length = 8 := rfl

#print axioms Invalid.done
#print axioms Invalid.path
#print axioms Invalid.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
