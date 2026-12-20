import Proofs.KzgVerifyBlobKzgProof.Decode
import Proofs.KzgVerifyBlobKzgProof.X86Invoke

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


open Crypto.BlsCoreVerifyPoint (Child)

structure Restored (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)

theorem Restored.regs (h : Launched l v base fast a s c) (r : Restored s t) :
    Registers l (stack a) t false := by
  have sp : t.regs.get .rsp = (stack a).body := by
    rw [r.sp,h.sp]
    change (stack a).body - 8#64 + 8#64 = _
    bv_omega
  exact ⟨sp,(r.saved 0).trans h.settings,(r.saved 1).trans h.blob,
    (r.saved 2).trans h.commitment,(r.saved 3).trans h.proof,(r.saved 5).trans h.valid,
    (r.saved 4).trans h.poly,r.live⟩

theorem Launched.resume {d : Nat} (p : Entry l v base fast auth a) (h : Launched l v base fast a s c)
    (r : Restored s t) (run : Child (stack a) d (l.worker.slot c.slot) (memory s) (memory t))
    (result : Parsed l v (memory t) (t.regs.get .rax) c) : Resumed l v base a t c := by
  obtain ⟨tr,patch⟩ := Trail.decode p.inputs h.step.room run
  refine ⟨r.pc.trans h.link,r.regs h,
    ⟨h.step.room,h.step.trail.trans tr,h.step.saved.trans patch.saved⟩,
    h.ready.keep (p.inputs.valid.worker h.step.room) patch,result⟩

#print axioms Restored.regs
#print axioms Launched.resume

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
