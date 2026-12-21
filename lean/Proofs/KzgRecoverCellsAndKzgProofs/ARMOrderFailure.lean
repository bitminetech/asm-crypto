import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderMachine

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending
open Crypto.Kzg.BatchImages.ARM64
open Crypto.HMACSHA256.ARM64 (frameMem)

open Blocks (returned returnLog)

structure Failure (c : Context) (l : Layout) (v : Input) (s t : State) : Prop extends Frame c l v s t where
  ref : reference v = (18,none)
  pc : t.pc = c.base + 1236#64
  status : t.readReg64 .x0 = 18

variable {c : Context} {l : Layout} {v : Input} {s t u w : State}

theorem Failure.readable (h : Failure c l v s t) (e : Entry l v s) :
    ExitTrace.Readable t ∧ frameBase .recover t = s.sp - 96#64 := by
  have fb : frameBase .recover t = s.sp - 96#64 := by
    simp only [frameBase,h.kept.stack]
    rfl
  have mem : t.mem = frameMem s 96 := h.saved
  refine ⟨⟨?_,?_⟩,fb⟩
  · rw [fb,e.frame.aligned]
    rfl
  · rw [fb,mem]
    exact e.frame.read

theorem Failure.done (h : Failure c l v s t) (e : Entry l v s) :
    Blocks.Stopped s (returned t) v := by
  obtain ⟨read,fb⟩ := h.readable e
  have mem : t.mem = frameMem s 96 := h.saved
  obtain ⟨rc,ok,stk,ret,memory,regs⟩ := leave_effect .recover t read.1 read.2
  rw [fb,BitVec.sub_add_cancel] at stk
  rw [fb,mem] at ret regs
  refine ⟨?_,ok.trans h.kept.live,stk,ret,?_,regs⟩
  · change reference v = ((runDecoded (leave .recover) t).readReg64 .x0,none)
    rw [rc,h.status,h.ref]
  · unfold returned
    rw [memory]
    exact h.kept.outside

theorem Failure.path (h : Failure c l v s t) (e : Entry l v s) :
    Path c t (returnLog t) (returned t) := by
  have read := (h.readable e).1
  have grant : Blocks.Allowed c .restore t := (leave_effect .recover t read.1 read.2).2.1.trans h.kept.live
  have linked : Crypto.Poly1305.ARM64.checkStraightLine
        (BatchImages.CellRoutine.ARM64.Calls.program .recover) 1236 (leave .recover) = true := by
      decide +kernel
  exact BatchImages.CellRoutine.ARM64.Placed.sequence (instructions := leave .recover)
      (start := 1236) linked h.pc h.image grant

theorem Failure.trace (h : Failure c l v s t) (k : Failure c l v u w)
    (stk : s.sp = u.sp)
    (e : Entry l v s) (f : Entry l v u)
    (ret : (frameMem s 96).read64 (s.sp - 96#64 + 8#64) =
      (frameMem u 96).read64 (u.sp - 96#64 + 8#64)) :
    returnLog t = returnLog w := by
  have pc := h.pc.trans k.pc.symm
  obtain ⟨read,fb⟩ := h.readable e
  obtain ⟨read',fb'⟩ := k.readable f
  have mem : t.mem = frameMem s 96 := h.saved
  have mem' : w.mem = frameMem u 96 := k.saved
  change t.sp = s.sp - 96#64 at fb
  change w.sp = u.sp - 96#64 at fb'
  rw [returnLog,returnLog,ExitTrace.return_events _ read,ExitTrace.return_events _ read',
    fb,fb',mem,mem',ret,pc,stk]

#print axioms Failure.done
#print axioms Failure.path
#print axioms Failure.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
