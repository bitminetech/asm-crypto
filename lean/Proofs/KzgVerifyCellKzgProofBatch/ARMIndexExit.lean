import Proofs.KzgVerifyCellKzgProofBatch.ARMIndexDecision

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)

def returned (t : State) := runDecoded (leave .cell) t
def returnLog (t : State) := decodedEvents (leave .cell) t

variable {c : Context} {l : Layout} {v : Input} {s t u w : State}

abbrev NoOutput := Stopped

theorem Invalid.readable (h : Invalid c l v s t) (e : Entry l v s) :
    ExitTrace.Readable t ∧ frameBase .cell t = s.sp - 96#64 := by
  have fb : frameBase .cell t = s.sp - 96#64 := by
    simp only [frameBase,h.kept.stack]
    change s.sp - 240#64 + 144#64 = _
    bv_omega
  have mem : t.mem = frameMem s 96 := h.saved
  refine ⟨⟨?_,?_⟩,fb⟩
  · rw [fb,e.frame.aligned]
    rfl
  · rw [fb,mem]
    exact e.frame.read

theorem Invalid.done (h : Invalid c l v s t) (e : Entry l v s) (live : s.status = .Running) :
    NoOutput s (returned t) v := by
  obtain ⟨read,fb⟩ := h.readable e
  have mem : t.mem = frameMem s 96 := h.saved
  obtain ⟨rc,ok,stk,ret,memory,regs⟩ := leave_effect .cell t read.1 read.2
  rw [fb,BitVec.sub_add_cancel] at stk
  rw [fb,mem] at ret regs
  refine ⟨?_,ok.trans (h.kept.live.trans live.symm),stk,ret,memory.trans mem,regs⟩
  change reference v = ((runDecoded (leave .cell) t).readReg64 .x0,none)
  rw [rc,h.status,h.ref]

theorem Invalid.path (h : Invalid c l v s t) (e : Entry l v s) :
    Path c t (returnLog t) (returned t) := by
  have read := (h.readable e).1
  have grant : Allowed c .restore t := (leave_effect .cell t read.1 read.2).2.1.trans h.kept.live
  exact step .restore h.pc h.image grant

theorem Invalid.trace (h : Invalid c l v s t) (k : Invalid c l v u w)
    (stk : s.sp = u.sp)
    (e : Entry l v s) (f : Entry l v u)
    (ret : (frameMem s 96).read64 (s.sp - 96#64 + 8#64) =
      (frameMem u 96).read64 (u.sp - 96#64 + 8#64)) :
    returnLog t = returnLog w := by
  have eq : stack s = stack u := by simp only [stack,stk]
  have sp := h.kept.stack.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans k.kept.stack.symm)
  have pc := h.pc.trans k.pc.symm
  obtain ⟨read,fb⟩ := h.readable e
  obtain ⟨read',fb'⟩ := k.readable f
  have mem : t.mem = frameMem s 96 := h.saved
  have mem' : w.mem = frameMem u 96 := k.saved
  rw [returnLog,returnLog,ExitTrace.return_events _ read,ExitTrace.return_events _ read',
    fb,fb',mem,mem',ret,pc,sp,stk]

theorem returnCost (t : State) : (returnLog t).length = 8 := rfl

#print axioms Invalid.done
#print axioms Invalid.path
#print axioms Invalid.trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
