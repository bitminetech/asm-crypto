import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceReturn

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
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


open Crypto.Kzg.BatchResult (required)

structure Segment (ctx : Context) (s : CPU) (e : Events) (t : CPU) (n : Nat) : Prop where
  path : Path ctx.profile ctx.base s e t
  mem : t.mem = s.mem
  size : e.length = n

variable {ctx : Context} {v : Input} {s t u : CPU} {proof : Bool} {d f : Events} {m n : Nat}

theorem Segment.append (a : Segment ctx s d t m) (b : Segment ctx t f u n) :
    Segment ctx s (d ++ f) u (m+n) :=
  ⟨a.path.append b.path,b.mem.trans a.mem,by rw [List.length_append,a.size,b.size]⟩

theorem Capacity.segment (h : Capacity ctx v s) :
    Segment ctx s (log .capacity s) (cpu .capacity s) (count .capacity) :=
  ⟨h.toStep.run,h.result.2,length _ _⟩

theorem Length.segment (h : Length ctx v proof s) :
    Segment ctx s (log (part proof) s) (cpu (part proof) s) (count (part proof)) :=
  ⟨h.toStep.run,h.result.2,length _ _⟩

theorem Early.segment (h : Early ctx proof s) :
    Segment ctx s (log (exitPart proof) s) (cpu (exitPart proof) s) (count (exitPart proof)) :=
  ⟨h.run,h.result.mem,length _ _⟩

def Matched (v : Input) :=
  required v.blobs.size ≤ v.capacity ∧ v.commitments.size = v.blobs.size ∧ v.proofs.size = v.blobs.size

inductive EndState (ctx : Context) (v : Input) (t : CPU) : Bool → Prop where
  | stop {short s} (ret : Returned short s t) (result : reference v = (code short,none)) :
      EndState ctx v t false
  | next (pos : t.pc = ctx.base + 72#64) (ok : Matched v) : EndState ctx v t true

theorem EndState.answer (h : EndState ctx v t false) :
    t.reg 10 = (reference v).1 ∧ (reference v).2 = none := by
  cases h with
  | stop ret result => rw [result]; exact ⟨ret.status,rfl⟩

def Bound := 25

structure Screen (ctx : Context) (v : Input) (s : CPU) (e : Events) (t : CPU) (ok : Bool) : Prop where
  run : Segment ctx s e t e.length
  bound : e.length ≤ Bound
  outcome : EndState ctx v t ok

theorem Segment.screen {ok : Bool} (h : Segment ctx s d t m)
    (bound : m ≤ Bound) (outcome : EndState ctx v t ok) : Screen ctx v s d t ok :=
  ⟨⟨h.path,h.mem,rfl⟩,h.size ▸ bound,outcome⟩

#print axioms Segment.append
#print axioms Capacity.segment
#print axioms Length.segment
#print axioms Early.segment
#print axioms EndState.answer
#print axioms Segment.screen
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
