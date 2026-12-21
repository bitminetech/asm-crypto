import Proofs.KzgRecoverCellsAndKzgProofs.ARMStartTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open BatchResult (required)
variable {l : Layout} {v : Input} {s t : State}

private theorem pairedGuard {u w : State} (ls : u.mem.canRead (u.readReg64 .x22) 8 = true)
    (lt : w.mem.canRead (w.readReg64 .x22) 8 = true) (pc : u.pc = w.pc) (sp : u.sp = w.sp)
    (ptr : u.readReg64 .x22 = w.readReg64 .x22)
    (cap : (capacity u false).toNat = (capacity w false).toNat) :
    decodedEvents (guardOps false) u = decodedEvents (guardOps false) w := by
  have fit : BatchImages.BlobCount 0 := by unfold BatchImages.BlobCount; decide
  exact guard_same u w false ls lt pc sp ptr fit fit rfl (BitVec.eq_of_toNat_eq cap)

theorem Entry.frontTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    front s = front t := by
  have init := h.startTrace g pc sp
  obtain ⟨a,b,_,d,e,ls⟩ := h.start
  obtain ⟨f,z,_,w,k,lt⟩ := g.start
  have pos := a.trans ((congrArg (· + 52#64) pc).trans f.symm)

  have eq : stack s = stack t := by simp only [stack,sp]
  have same := pairedGuard ls lt pos
    (b.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans z.symm)) (d.trans w.symm)
    (e.trans k.symm)
  exact congrArg₂ List.append init same

namespace Blocks

variable {c : Context}

structure Loaded (c : Context) (s : State) : Prop where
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

def shortLog (s : State) := front s ++ decodedEvents (code .short) (guarded s) ++
  decodedEvents (leave .recover) (beforeLeave .recover s)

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
