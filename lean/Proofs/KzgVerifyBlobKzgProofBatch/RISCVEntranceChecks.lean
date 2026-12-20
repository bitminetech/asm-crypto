import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntrancePublic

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

def afterCapacity (s : CPU) := cpu .capacity s
def afterKeys (s : CPU) := cpu (part false) (afterCapacity s)
def afterProofs (s : CPU) := cpu (part true) (afterKeys s)

structure Checks (ctx : Context) (v : Input) (s : CPU) : Prop where
  cap : Capacity ctx v s
  short : v.capacity < required v.blobs.size → Early ctx true (afterCapacity s)
  keys : required v.blobs.size ≤ v.capacity → Length ctx v false (afterCapacity s)
  badKeys : required v.blobs.size ≤ v.capacity → v.commitments.size ≠ v.blobs.size →
    Early ctx false (afterKeys s)
  proofs : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    Length ctx v true (afterKeys s)
  badProofs : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    v.proofs.size ≠ v.blobs.size → Early ctx false (afterProofs s)

variable {ctx : Context} {v : Input} {s t : CPU}

theorem advanced (h : Length ctx v true s) (ok : v.proofs.size = v.blobs.size) :
    (cpu (part true) s).pc = ctx.base + 72#64 := by
  have eq := h.result.1
  rw [if_pos (show observed v true = v.blobs.size from ok)] at eq
  exact eq

def Restored (s u : CPU) : Prop :=
  ∃ short i, Returned short i u ∧ snapshot i = snapshot s ∧ i.mem = s.mem

theorem Checks.pair (h : Checks ctx v s) (g : Checks ctx v t) (p : Public s t) :
    ∃ e u z ok, Screen ctx v s e u ok ∧ Screen ctx v t e z ok ∧
      (ok = true → u = afterProofs s ∧ z = afterProofs t) ∧
      (ok = false → Restored s u ∧ Restored t z) := by
  obtain ⟨a,p1⟩ := p.capacity h.cap g.cap
  change Public (afterCapacity s) (afterCapacity t) at p1
  by_cases short : v.capacity < required v.blobs.size
  · have l := h.short short
    have r := g.short short
    have ref : reference v = (code true,none) := Crypto.Kzg.BatchResult.short _ short
    have trace := p1.exit l r
    refine ⟨_,_,cpu (exitPart true) (afterCapacity t),false,(h.cap.segment.append l.segment).screen (by decide) (.stop l.result ref),?_,by simp,
      fun _ => ⟨⟨_,_,l.result,h.cap.frame,h.cap.segment.mem⟩,
        ⟨_,_,r.result,g.cap.frame,g.cap.segment.mem⟩⟩⟩
    rw [a,trace]
    exact (g.cap.segment.append r.segment).screen (by decide) (.stop r.result ref)
  have space := Nat.le_of_not_lt short
  have k := h.keys space
  have q := g.keys space
  obtain ⟨b,p2⟩ := p1.compare k q
  change Public (afterKeys s) (afterKeys t) at p2
  by_cases keys : v.commitments.size ≠ v.blobs.size
  · have l := h.badKeys space keys
    have r := g.badKeys space keys
    have ref : reference v = (code false,none) := mismatch v space (.inl keys)
    have trace := p2.exit l r
    refine ⟨_,_,cpu (exitPart false) (afterKeys t),false,((h.cap.segment.append k.segment).append l.segment).screen (by decide) (.stop l.result ref),?_,by simp,
      fun _ => ⟨⟨_,_,l.result,k.frame.trans h.cap.frame,k.segment.mem.trans h.cap.segment.mem⟩,
        ⟨_,_,r.result,q.frame.trans g.cap.frame,q.segment.mem.trans g.cap.segment.mem⟩⟩⟩
    rw [a,b,trace]
    exact ((g.cap.segment.append q.segment).append r.segment).screen (by decide) (.stop r.result ref)
  have keys := Classical.byContradiction keys
  have d := h.proofs space keys
  have f := g.proofs space keys
  obtain ⟨c,p3⟩ := p2.compare d f
  change Public (afterProofs s) (afterProofs t) at p3
  by_cases proofs : v.proofs.size ≠ v.blobs.size
  · have l := h.badProofs space keys proofs
    have r := g.badProofs space keys proofs
    have ref : reference v = (code false,none) := mismatch v space (.inr proofs)
    have trace := p3.exit l r
    refine ⟨_,_,cpu (exitPart false) (afterProofs t),false,(((h.cap.segment.append k.segment).append d.segment).append l.segment).screen (by decide) (.stop l.result ref),?_,by simp,
      fun _ => ⟨⟨_,_,l.result,d.frame.trans (k.frame.trans h.cap.frame),d.segment.mem.trans (k.segment.mem.trans h.cap.segment.mem)⟩,
        ⟨_,_,r.result,f.frame.trans (q.frame.trans g.cap.frame),f.segment.mem.trans (q.segment.mem.trans g.cap.segment.mem)⟩⟩⟩
    rw [a,b,c,trace]
    exact (((g.cap.segment.append q.segment).append f.segment).append r.segment).screen (by decide) (.stop r.result ref)
  have proofs := Classical.byContradiction proofs
  have ok : Matched v := ⟨space,keys,proofs⟩
  refine ⟨_,_,afterProofs t,true,(((h.cap.segment.append k.segment).append d.segment)).screen (by decide) (.next (advanced d proofs) ok),?_,fun _ => ⟨rfl,rfl⟩,by simp⟩
  rw [a,b,c]
  exact (((g.cap.segment.append q.segment).append f.segment)).screen (by decide) (.next (advanced f proofs) ok)

theorem Checks.frame (h : Checks ctx v s) (ok : Matched v) :
    snapshot (afterProofs s) = snapshot s ∧ (afterProofs s).mem = s.mem := by
  have k := h.keys ok.1
  have d := h.proofs ok.1 ok.2.1
  exact ⟨d.frame.trans (k.frame.trans h.cap.frame),
    d.segment.mem.trans (k.segment.mem.trans h.cap.segment.mem)⟩

#print axioms Checks.frame
#print axioms advanced
#print axioms Checks.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
