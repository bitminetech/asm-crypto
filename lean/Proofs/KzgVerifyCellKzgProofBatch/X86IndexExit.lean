import Proofs.KzgVerifyCellKzgProofBatch.X86IndexDecision

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

def returned (t : Cpu) := execute (leave .cell) t
def returnLog (t : Cpu) := rangeEvents (leave .cell) t

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu}

/-- A rejected call may have pushed a link below the saved-register area. -/
def NoOutput (s t : Cpu) (v : Input) : Prop :=
  let m := stackMemory .cell s
  reference v = (t.regs.get .rax,none) ∧
  t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp + 8 ∧
  t.rip = m.readSize .q (s.regs.get .rsp) ∧
  Layout.StackOnly (stack s) (byteView s.mem) (byteView t.mem) ∧
  ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
    m.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

theorem noOutput (h : Stopped s t v) (e : Entry l v s) : NoOutput s t v := by
  obtain ⟨ref,live,stk,pos,mem,regs⟩ := h
  refine ⟨ref,live,stk,pos,?_,regs⟩
  rw [mem]
  exact spilled e.space.room

theorem Invalid.done (h : Invalid c l v s t) (e : Entry l v s) :
    NoOutput s (returned t) v := by
  have fb : t.regs.get .rsp + locals .cell = s.regs.get .rsp - 48#64 := by
    rw [h.kept.stack]
    change s.regs.get .rsp - 248#64 + 200#64 = _
    bv_omega
  obtain ⟨link,saved⟩ := h.saved
  obtain ⟨rc,live,_,stk,ret,memory,regs⟩ := leave_effect .cell t h.kept.live
    (by rw [fb,BitVec.sub_add_cancel,link]; exact e.link)
  rw [fb] at stk
  rw [fb,BitVec.sub_add_cancel,link] at ret
  rw [fb] at regs
  refine ⟨?_,live,stk.trans (by bv_omega),ret,?_,fun i => (regs i).trans (saved i)⟩
  · change reference v = ((execute (leave .cell) t).regs.get .rax,none)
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
