import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.HMACSHA256.ARM64 (frameMem)


attribute [local irreducible] cpu

structure Same (s t : State) : Prop where
  stack : s.sp = t.sp
  cfg : s.readReg64 .x0 = t.readReg64 .x0
  blobs : s.readReg64 .x1 = t.readReg64 .x1
  keys : s.readReg64 .x2 = t.readReg64 .x2
  proofs : s.readReg64 .x3 = t.readReg64 .x3
  scratch : s.readReg64 .x4 = t.readReg64 .x4
  out : s.readReg64 .x5 = t.readReg64 .x5
  link : s.readReg64 .lr = t.readReg64 .lr

variable {ctx : Context} {v : Input} {s t u z : State} {e : Events} {ok : Bool}

theorem Save.link (h : Save ctx s) :
    let u := cpu .save s
    u.mem.read64 (frameBase .blob u + 8#64) = s.readReg64 .lr := by
  have sp : (cpu .save s).sp = s.sp - 176#64 := congrArg Snapshot.stack h.preserves.args
  have eq : frameBase .blob (cpu .save s) = s.sp - 96#64 := by
    simp only [frameBase,sp]
    bv_omega
  dsimp only
  rw [eq,h.preserves.mem,savedLink]

theorem Entry.public (h : Entry ctx v s) (g : Entry ctx v t) (p : Same s t) :
    Public (cpu .save s) (cpu .save t) := by
  refine ⟨?_,h.toSave.link.trans (p.link.trans g.toSave.link.symm)⟩
  rw [h.toSave.preserves.args,g.toSave.preserves.args]
  unfold captured
  rw [Snapshot.mk.injEq]
  refine ⟨?_,p.cfg,p.blobs,p.keys,p.proofs,p.scratch,p.out,BitVec.eq_of_toNat_eq (h.blobs.trans g.blobs.symm)⟩
  exact congrArg (fun n : BitVec 64 => n - 176#64) p.stack

inductive Outcome (ctx : Context) (v : Input) (s u : State) : Bool → Prop where
  | rejected (ref : u.readReg64 .x0 = (reference v).1 ∧ (reference v).2 = none)
      (restore : Restoration s u) : Outcome ctx v s u false
  | accepted (matched : Matched v) (actual : u = opened s) (frame : Preserved s u)
      (pos : u.pc = ctx.base + 92#64) : Outcome ctx v s u true

structure Run (ctx : Context) (v : Input) (s : State) (e : Events) (u : State) (ok : Bool) : Prop where
  path : LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s e u
  bound : e.length ≤ count .save + Bound
  result : Outcome ctx v s u ok

theorem Entry.join (h : Entry ctx v s) (body : Screen ctx v (cpu .save s) e u ok)
    (pass : ok = true → u = opened s)
    (fail : ok = false → Restored (cpu .save s) u) :
    Run ctx v s (log .save s ++ e) u ok := by
  refine ⟨h.toSave.run.append body.run.path,?_,?_⟩
  · rw [List.length_append,length]
    exact Nat.add_le_add_left body.bound _
  · cases ok
    · exact .rejected body.outcome.answer (h.toSave.restore (fail rfl))
    · cases body.outcome with
      | next pos matched =>
        exact .accepted matched (pass rfl) ((pass rfl).symm ▸ (h.ok matched).1) pos

theorem Entry.pair (h : Entry ctx v s) (g : Entry ctx v t) (p : Same s t) :
    ∃ e u z ok, Run ctx v s e u ok ∧ Run ctx v t e z ok := by
  obtain ⟨d,i,j,k,l,r,good,bad⟩ := h.checks.pair g.checks (h.public g p)
  have eq := h.toSave.trace g.toSave p.stack p.blobs
  refine ⟨_,i,j,k,h.join l (fun a => (good a).1) (fun a => (bad a).1),?_⟩
  rw [eq]
  exact g.join r (fun a => (good a).2) (fun a => (bad a).2)

#print axioms Entry.public
#print axioms Entry.join
#print axioms Entry.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
