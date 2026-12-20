import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceStep

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages (BlobCount CountField)
open Crypto.Kzg.BatchResult (required)
open Crypto.Kzg.BatchImages.X86_64 (guard_effect guard_same capacity)
open Crypto.Kzg.BatchImages.X86_64.Lengths (site value n branch same_trace)

def amount (s : Cpu) := Crypto.Kzg.BatchImages.X86_64.count s true

structure Capacity (ctx : Context) (v : Input) (s : Cpu) : Prop extends Step ctx .capacity s where
  fits : BlobCount (amount s)
  size : (amount s).toNat = v.blobs.size
  space : (capacity s true).toNat = v.capacity
  live : s.ms = none
  target : canonical (s.rip + 2261#64) = true

def field (proof : Bool) : CountField := if proof then .blobProofs else .blobCommitments
def part (proof : Bool) : Part := if proof then .proofs else .keys
def observed (v : Input) (proof : Bool) := if proof then v.proofs.size else v.commitments.size

structure Length (ctx : Context) (v : Input) (proof : Bool) (s : Cpu) : Prop
    extends Step ctx (part proof) s where
  expected : (n s (field proof)).toNat = v.blobs.size
  actual : (value s (field proof)).toNat = observed v proof
  live : s.ms = none
  target : canonical (s.rip + Crypto.Kzg.BatchImages.X86_64.Lengths.bad (field proof)) = true

variable {ctx : Context} {v : Input} {s t : Cpu} {proof : Bool}

theorem Capacity.result (h : Capacity ctx v s) :
    let u := cpu .capacity s
    u.rip = ctx.base + (if v.capacity < required v.blobs.size then 2288#64 else 49#64) ∧
    u.mem = s.mem ∧ u.ms = none := by
  obtain ⟨pos,ram,alive⟩ := guard_effect s true h.live h.fits h.target
  refine ⟨?_,ram,alive⟩
  have sz : (Crypto.Kzg.BatchImages.X86_64.count s true).toNat = v.blobs.size := h.size
  unfold cpu block
  rw [pos,h.pc,h.space,sz,BitVec.add_assoc]
  split <;> rfl

theorem Capacity.trace (h : Capacity ctx v s) (g : Capacity ctx v t)
    (ptr : s.regs.get .r14 = t.regs.get .r14) : log .capacity s = log .capacity t := by
  exact guard_same s t true h.live g.live (h.pc.trans g.pc.symm) ptr

theorem Length.agrees (h : Length ctx v proof s) :
    value s (field proof) = n s (field proof) ↔ observed v proof = v.blobs.size := by
  rw [← h.actual,← h.expected]
  exact ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩

theorem Length.result (h : Length ctx v proof s) :
    let u := cpu (part proof) s
    u.rip = ctx.base + (if observed v proof = v.blobs.size then
      (if proof then 69#64 else 59#64) else 2308#64) ∧
    u.mem = s.mem ∧ u.ms = none := by
  obtain ⟨pos,ram,alive⟩ := Crypto.Kzg.BatchImages.X86_64.Lengths.branch s (field proof) h.live h.target
  have eq : block (part proof) = Crypto.Kzg.BatchImages.X86_64.Lengths.ops (field proof) := by cases proof <;> rfl
  unfold cpu
  rw [eq]
  refine ⟨?_,ram,alive⟩
  rw [pos,h.pc,BitVec.add_assoc]
  simp only [h.agrees]
  by_cases ok : observed v proof = v.blobs.size
  · rw [if_pos ok,if_pos ok];cases proof <;> rfl
  · rw [if_neg ok,if_neg ok];cases proof <;> rfl

theorem Length.trace (h : Length ctx v proof s) (g : Length ctx v proof t)
    (ptr : s.regs.get (site (field proof)).ptr = t.regs.get (site (field proof)).ptr) :
    log (part proof) s = log (part proof) t := by
  have eq := same_trace s t (field proof) h.live g.live (h.pc.trans g.pc.symm) ptr
  cases proof <;> exact eq

#print axioms Capacity.result
#print axioms Capacity.trace
#print axioms Length.agrees
#print axioms Length.result
#print axioms Length.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
