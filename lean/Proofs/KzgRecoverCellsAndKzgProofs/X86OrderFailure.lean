import Proofs.KzgRecoverCellsAndKzgProofs.X86OrderMachine

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending
open Crypto.Kzg.BatchImages.X86_64
open Crypto.X86_64 (byteView)

open Blocks (returned returnLog)

structure Failure (c : Context) (l : Layout) (v : Input) (s t : Cpu) : Prop extends Frame c l v s t where
  ref : reference v = (18,none)
  pc : t.rip = c.base + 1339#64
  status : t.regs.get .rax = 18

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu}

theorem Failure.done (h : Failure c l v s t) (e : Entry l v s) :
    Blocks.Stopped s (returned t) v := by
  have fb : t.regs.get .rsp + locals .recover = s.regs.get .rsp - 48#64 := by
    rw [h.kept.stack]
    change s.regs.get .rsp - 88#64 + 40#64 = _
    bv_omega
  have link := h.saved.1.trans (Blocks.savedLink s)
  have saved := fun i => (h.saved.2 i).trans (Blocks.savedWord s i)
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

theorem Failure.path (h : Failure c l v s t) (grant : Blocks.Allowed c .restore t) :
    Path c t (returnLog t) (returned t) := by
  exact Blocks.step .restore h.pc h.image grant

theorem Failure.trace (h : Failure c l v s t) (k : Failure c l v u w)
    (stk : s.regs.get .rsp = u.regs.get .rsp) :
    returnLog t = returnLog w := by
  have eq : stack s = stack u := by simp only [stack,stk]
  have sp := h.kept.stack.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans k.kept.stack.symm)
  have pc := h.pc.trans k.pc.symm
  rw [returnLog,returnLog,ExitTrace.return_events _ h.kept.live,
    ExitTrace.return_events _ k.kept.live,pc,sp]

#print axioms Failure.done
#print axioms Failure.path
#print axioms Failure.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
