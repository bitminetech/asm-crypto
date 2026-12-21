import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStartTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open BatchResult (required)
variable {l : Layout} {v : Input} {s t : CPU}

theorem Entry.frontTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    front s = front t := by
  have init := h.startTrace g pc sp
  obtain ⟨a,b,_,d,e⟩ := h.start
  obtain ⟨f,z,_,w,k⟩ := g.start
  have pos := a.trans ((congrArg (· + 40#64) pc).trans f.symm)
  rw [front,front,init]
  rw [guard_same (started s) (started t) false pos (d.trans w.symm)]

namespace Blocks

variable {c : Context}

structure Loaded (c : Context) (s : CPU) : Prop where
  pc : s.pc = c.base
  image : Installed c s
  save : Allowed c .save s
  gate : Allowed c .capacity (started s)

theorem Loaded.guard (r : Loaded c s) (h : Entry l v s) :
    Path c s (front s) (guarded s) := by
  have pos : s.pc = c.base + BitVec.ofNat 64 (offset .save) := by rw [r.pc];exact (BitVec.add_zero _).symm
  have first := step .save pos r.image r.save
  have next : (started s).pc = c.base + BitVec.ofNat 64 (offset .capacity) := by
    rw [h.start.1,r.pc]
    rfl
  exact first.append (step .capacity next (keep first r.image) r.gate)

def shortLog (s : CPU) := front s ++ observations (code .short) (guarded s) ++
  observations (leave .recover) (beforeLeave .recover s)

theorem Loaded.short (r : Loaded c s) (h : Entry l v s) (small : v.capacity < required 0)
    (report : Allowed c .short (guarded s))
    (restore : Allowed c .shortLeave (beforeLeave .recover s)) :
    Path c s (shortLog s) (shortRun .recover s) := by
  have first := r.guard h
  have pc : (guarded s).pc = c.base + BitVec.ofNat 64 (offset .short) := by
    rw [h.branch.1,if_pos small,r.pc]
    rfl
  have second := first.append (step .short pc (keep first r.image) report)
  have dest : (beforeLeave .recover s).pc = c.base + BitVec.ofNat 64 (offset .shortLeave) := by
    rw [(h.short small).1,r.pc]
    rfl
  exact second.append (step .shortLeave dest (keep second r.image) restore)

#print axioms Loaded.guard
#print axioms Loaded.short
end Blocks

#print axioms Entry.frontTrace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
