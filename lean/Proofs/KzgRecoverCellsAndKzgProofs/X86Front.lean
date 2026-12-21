import Proofs.KzgRecoverCellsAndKzgProofs.X86StartTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open BatchResult (required)
variable {l : Layout} {v : Input} {s t : Cpu}

theorem Entry.frontTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    front s = front t := by
  have init := h.startTrace g pc sp
  obtain ⟨a,b,_,d,e,ls⟩ := h.start
  obtain ⟨f,z,_,w,k,lt⟩ := g.start
  have pos := a.trans ((congrArg (· + 32#64) pc).trans f.symm)
  rw [front,front,init]
  rw [guard_same (started s) (started t) false ls lt pos (d.trans w.symm)]

namespace Blocks

variable {c : Context}

structure Loaded (c : Context) (s : Cpu) : Prop where
  pc : s.rip = c.base
  image : Installed c s
  save : Allowed c .save s
  gate : Allowed c .capacity (started s)

theorem Loaded.guard (r : Loaded c s) (h : Entry l v s) :
    Path c s (front s) (guarded s) := by
  have pos : s.rip = c.base + BitVec.ofNat 64 (offset .save) := by rw [r.pc];exact (BitVec.add_zero _).symm
  have first := step .save pos r.image r.save
  have next : (started s).rip = c.base + BitVec.ofNat 64 (offset .capacity) := by
    rw [h.start.1,r.pc]
    rfl
  exact first.append (step .capacity next (keep first r.image) r.gate)

def shortLog (s : Cpu) := front s ++ rangeEvents (code .short) (guarded s) ++
  rangeEvents (leave .recover) (beforeLeave .recover s)

theorem Loaded.short (r : Loaded c s) (h : Entry l v s) (small : v.capacity < required 0)
    (report : Allowed c .short (guarded s))
    (restore : Allowed c .shortLeave (beforeLeave .recover s)) :
    Path c s (shortLog s) (shortRun .recover s) := by
  have first := r.guard h
  have pc : (guarded s).rip = c.base + BitVec.ofNat 64 (offset .short) := by
    rw [h.branch.1,if_pos small,r.pc]
    rfl
  have second := first.append (step .short pc (keep first r.image) report)
  have dest : (beforeLeave .recover s).rip = c.base + BitVec.ofNat 64 (offset .shortLeave) := by
    rw [(h.short small).1,r.pc]
    rfl
  exact second.append (step .shortLeave dest (keep second r.image) restore)

#print axioms Loaded.guard
#print axioms Loaded.short
end Blocks

#print axioms Entry.frontTrace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
