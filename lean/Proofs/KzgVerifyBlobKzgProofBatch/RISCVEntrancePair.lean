import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Crypto.Kzg.BatchImages.RISCV64 (startCode ops reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages.RISCV64 (stackMemory)
open Crypto.Poly1305.RISCV64 (reservedStack)

attribute [local irreducible] cpu

structure Same (s t : CPU) : Prop where
  stack : s.reg 2 = t.reg 2
  cfg : s.reg 10 = t.reg 10
  blobs : s.reg 11 = t.reg 11
  keys : s.reg 12 = t.reg 12
  proofs : s.reg 13 = t.reg 13
  scratch : s.reg 14 = t.reg 14
  out : s.reg 15 = t.reg 15

variable {ctx : Context} {v : Input} {s t u z : CPU} {e : Events} {ok : Bool}

theorem Entry.public (h : Entry ctx v s) (g : Entry ctx v t) (p : Same s t) :
    Public (cpu .save s) (cpu .save t) := by
  refine ⟨?_⟩
  rw [h.toSave.preserves.args,g.toSave.preserves.args]
  unfold captured reservedStack
  rw [Snapshot.mk.injEq]
  refine ⟨?_,p.cfg,p.blobs,p.keys,p.proofs,p.scratch,p.out,BitVec.eq_of_toNat_eq (h.blobs.trans g.blobs.symm)⟩
  exact congrArg (fun n : BitVec 64 => n - 160#64) p.stack

inductive Outcome (ctx : Context) (v : Input) (s u : CPU) : Bool → Prop where
  | rejected (ref : u.reg 10 = (reference v).1 ∧ (reference v).2 = none)
      (restore : Restoration s u) : Outcome ctx v s u false
  | accepted (matched : Matched v) (actual : u = opened s) (frame : Preserved s u)
      (pos : u.pc = ctx.base + 72#64) : Outcome ctx v s u true

structure Run (ctx : Context) (v : Input) (s : CPU) (e : Events) (u : CPU) (ok : Bool) : Prop where
  path : Path ctx.profile ctx.base s e u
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
