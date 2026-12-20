import Proofs.KzgVerifyKzgProof.Decode
import Proofs.KzgVerifyKzgProof.RISCVInvoke

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


open Crypto.BlsCoreVerifyPoint (Child)

structure Restored (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  sp : t.reg 2#5 = s.reg 2#5
  saved : ∀ slot ∈ frameSlots, t.reg slot.register = s.reg slot.register
  fixed : BlsXmd.RISCV64.Plain s t

theorem Restored.regs (h : Launched l v base a s c) (r : Restored s t) :
    Registers l (stack a) t false := by
  have sp : t.reg 2#5 = (stack a).body := by
    rw [r.sp,h.sp]
    exact BitVec.sub_zero _
  exact ⟨sp,
    (r.saved ⟨2,9#5⟩ (by decide)).trans h.settings,
    (r.saved ⟨3,18#5⟩ (by decide)).trans h.commitment,
    (r.saved ⟨4,19#5⟩ (by decide)).trans h.z,
    (r.saved ⟨5,20#5⟩ (by decide)).trans h.y,
    (r.saved ⟨6,21#5⟩ (by decide)).trans h.proof,
    (r.saved ⟨8,23#5⟩ (by decide)).trans h.valid,
    (r.saved ⟨9,24#5⟩ (by decide)).trans h.area⟩

theorem Launched.resume {d : Nat} (p : Entry l v base a) (h : Launched l v base a s c)
    (r : Restored s t) (run : Child (stack a) d (l.worker.slot c.slot) (memory s) (memory t))
    (result : Parsed l v (memory t) (t.reg 10#5) c) : Resumed l v base a t c := by
  obtain ⟨tr,patch⟩ := Trail.decode p.inputs h.step.room run
  refine ⟨r.pc.trans h.link,r.regs h,
    ⟨h.step.room,h.step.trail.trans tr,h.step.saved.trans patch.saved,⟨r.fixed.gp.trans h.step.fixed.gp,r.fixed.tp.trans h.step.fixed.tp⟩⟩,
    h.ready.keep (p.inputs.valid.worker h.step.room) patch,result⟩

#print axioms Restored.regs
#print axioms Launched.resume

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
