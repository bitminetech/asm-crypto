import Proofs.KzgVerifyBlobKzgProofBatch.GeneratorFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferFront

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Crypto.Kzg.VerifyImpl.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)

open Differences (tmp Generator)
open Crypto.BlsSkToPk (Literals install)
open Crypto.Kzg.BatchImages.Workspace (Ready)

structure GenSetup (ctx : Context) (r : Region) (s : State) where
  xy : Site ctx .generator s
  before : s.readReg64 .x28 = r.base + 524328#64
  middle : State
  moved : middle = xy.out
  one : Site ctx .one middle
  after : middle.readReg64 .x28 = r.base + 524328#64
  fixed : Literals s.mem (origin ctx.base s .generator) (origin ctx.base middle .one)
  valid : (⟨origin ctx.base middle .one,48⟩ : Region).Valid
  apart : (tmp r).Disjoint ⟨origin ctx.base middle .one,48⟩

variable {ctx : Context} {r : Region} {s t : State} {cap n : Nat}

theorem GenSetup.dest (h : GenSetup ctx r s) :
    destAddr s .generator = (tmp r).base ∧ destAddr h.middle .one = (tmp r).base + 96#64 := by
  simp only [destAddr,h.before,h.after,BitVec.add_assoc]
  exact ⟨rfl,by change _ = r.base + 524792#64 + 96#64;rw [BitVec.add_assoc];rfl⟩

theorem GenSetup.first (h : GenSetup ctx r s) :
    h.middle.sp = s.sp ∧
    h.middle.mem = copyWords s.mem (tmp r).base (origin ctx.base s .generator) 12 := by
  obtain ⟨_,sp,m,_⟩ := h.xy.result
  rw [h.dest.1] at m
  rw [h.moved]
  exact ⟨sp,m⟩

def GenSetup.trace (h : GenSetup ctx r s) : Events := h.xy.trace ++ h.one.trace

theorem GenSetup.result (h : GenSetup ctx r s) (ready : Ready r cap n) :
    h.one.out.pc = ctx.base + 984#64 ∧ h.one.out.sp = s.sp ∧
    Generator r s.mem h.one.out.mem ∧ h.trace.length ≤ 300 := by
  obtain ⟨last,stack,copy,bound⟩ := h.one.result
  refine ⟨last,stack.trans h.first.1,Generator.of_install ready h.fixed h.valid h.apart ?_,?_⟩
  · rw [copy,h.dest.2,h.first.2]
    rfl
  · rw [trace,List.length_append]
    exact Nat.add_le_add h.xy.result.2.2.2 bound

theorem GenSetup.pair (h : GenSetup ctx r s) (g : GenSetup ctx r t)
    (stack : s.sp = t.sp) :
    h.trace = g.trace ∧ h.one.out.sp = g.one.out.sp := by
  have mid := h.first.1.trans (stack.trans g.first.1.symm)
  have xy := h.xy.same g.xy stack rfl (h.dest.1.trans g.dest.1.symm)
  have one := h.one.same g.one mid rfl (h.dest.2.trans g.dest.2.symm)
  exact ⟨by rw [trace,trace,xy,one],h.one.result.2.1.trans (mid.trans g.one.result.2.1.symm)⟩

#print axioms GenSetup.dest
#print axioms GenSetup.first
#print axioms GenSetup.result
#print axioms GenSetup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
