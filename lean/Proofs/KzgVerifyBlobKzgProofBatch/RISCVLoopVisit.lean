import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowPairFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Initial (records)
open Validation (Run Support Reached Turn Trace guardLog jumpLog guard_same jump_same gateTrace)
open Loops (testState backState)
open Reject (next passLog)
variable {p : Validation.Context} {parent : BorrowScope} {ticks : Nat → Nat} {i : Nat}
    {child : Extension (records p parent)} {m n : Machine} {a d start start' : CPU}
    {v : Input} {w : Buffers} {batch batch' : Batch}

structure PointRights (parent : BorrowScope) (p : Validation.Context) (v : Input) (w : Buffers) : Prop where
  key : ∀ j, j < v.blobs.size →
    PlacementAt (records p parent) ((w.layout v j).row.point w.commitments false) p.stack
  proof : ∀ j, j < v.blobs.size →
    PlacementAt (records p parent) ((w.layout v j).row.point w.proofs true) p.stack

structure LoopVisit (parent : BorrowScope) (p : Validation.Context)
    (child : Extension (records p parent)) (env : Ambient parent) (tick : Nat)
    (v : Input) (w : Buffers) (i : Nat) (m : Machine) (s a : CPU)
    (tr : Trace) (n : Machine) (u x : CPU) (check : Option Check) : Prop where
  run : Run p v w i s tr u check
  visit : Visit (records p parent) child env tick m s a tr.observations n u x

theorem validationPair {i : Nat} {s t : CPU} {m n : Machine} {a d : CPU} {batch batch' : Batch}
    (accept : Contains child (Decoder (records p parent)))
    (compute : Contains child (Computing (records p parent)))
    (grant : PointRights parent p v w)
    (h : Support parent ticks p v w start) (g : Support parent ticks p v w start')
    (env other : Ambient parent) (tick : Nat)
    (left : Reached p v w start i s) (right : Reached p v w start' i t)
    (data : Rows v w.scratch s.mem i batch) (data' : Rows v w.scratch t.mem i batch')
    (gr : Rights (records p parent) s) (gr' : Rights (records p parent) t)
    (live : Live parent m s a) (live' : Live parent n t d) :
    ∃ tr r u x q z y k,
      LoopVisit parent p child env tick v w i m s a tr r u x k ∧
      LoopVisit parent p child other tick v w i n t d tr q z y k := by
  have trace := guard_same (h.guard left) (g.guard right) ((h.stack left).trans (g.stack right).symm)
  obtain ⟨m1,a1,front⟩ := (Flow.wrapper (ctx := records p parent) (child := child) gr (h.guard left).run).visit env tick live
  obtain ⟨n1,d1,front'⟩ := (Flow.wrapper (ctx := records p parent) (child := child) gr' (g.guard right).run).visit other tick live'
  change Visit _ _ _ _ _ _ _ (nativeEvents (guardLog s)) _ (testState s) _ at front
  change Visit _ _ _ _ _ _ _ (nativeEvents (guardLog t)) _ (testState t) _ at front'
  by_cases lt : i < v.blobs.size
  case neg =>
    have done := Nat.le_of_not_lt lt
    refine ⟨_,m1,_,a1,n1,testState t,d1,none,⟨.stop done (h.guard left),front⟩,?_⟩
    rw [trace]
    exact ⟨.stop done (g.guard right),front'⟩
  rw [← trace] at front'
  obtain ⟨row,m2,u,a2,n2,z,d2,check,l,r,same⟩ :=
    rowPair accept compute (grant.key i lt) (grant.proof i lt) (h.sites left lt) (g.sites right lt)
      front.rights front'.rights env other front.finish front.live front'.live
  have one : Turn p v w i s row u check := ⟨h.valid,lt,h.guard left,l.body⟩
  have two : Turn p v w i t row z check := ⟨g.valid,lt,g.guard right,r.body⟩
  have lhs := front.append l.visit
  have rhs := front'.append r.visit
  have stack := (h.returned left one).trans (g.returned right two).symm
  by_cases ok : u.reg 10 = 0
  case neg =>
    have bad : z.reg 10 ≠ 0 := fun e => ok (same.trans e)
    have exit := h.failure left one ok
    have exit' := g.failure right two bad
    obtain ⟨failure,raw⟩ := one.failure data ok
    obtain ⟨failure',raw'⟩ := two.failure data' bad
    have log := Reject.same_trace check u z (exit.pc.trans exit'.pc.symm) stack raw raw'
    obtain ⟨m3,a3,final⟩ := lhs.follow (.wrapper lhs.rights
      (Reject.rejected_placed failure exit.profile p.base u exit.pc exit.code exit.entry raw exit.grants).1)
    obtain ⟨n3,d3,final'⟩ := rhs.follow (.wrapper rhs.rights
      (Reject.rejected_placed failure' exit'.profile p.base z exit'.pc exit'.code exit'.entry raw' exit'.grants).1)
    refine ⟨_,m3,_,a3,n3,Reject.out check z,d3,_,⟨.fail one ok exit,final⟩,?_⟩
    rw [trace,log]
    rw [trace] at final'
    exact ⟨.fail two bad exit',final'⟩
  have ok' := same.symm.trans ok
  have phase := one.body.checked.2.1 ok
  subst check
  have resume := h.success left one ok
  have resume' := g.success right two ok'
  have gate := gateTrace (ctx := p) resume.gate resume'.gate
  have jump := jump_same resume.jump resume'.jump stack
  obtain ⟨_,after⟩ := one.advance data ok resume.gate resume.jump
  obtain ⟨_,after'⟩ := two.advance data' ok' resume'.gate resume'.jump
  obtain ⟨_,_,branch⟩ := lhs.follow (.wrapper lhs.rights (resume.gate.run ok).1)
  obtain ⟨_,_,branch'⟩ := rhs.follow (.wrapper rhs.rights (resume'.gate.run ok').1)
  obtain ⟨_,_,back⟩ := branch.follow (.wrapper branch.rights resume.jump.run)
  obtain ⟨_,_,back'⟩ := branch'.follow (.wrapper branch'.rights resume'.jump.run)
  change Visit _ _ _ _ _ _ _ (nativeEvents (guardLog s) ++ row.observations ++
    nativeEvents (passLog .proof p.base u) ++ nativeEvents (jumpLog (next .proof p.base u))) _ _ _ at back
  change Visit _ _ _ _ _ _ _ (nativeEvents (guardLog s) ++ row.observations ++
    nativeEvents (passLog .proof p.base z) ++ nativeEvents (jumpLog (next .proof p.base z))) _ _ _ at back'
  rw [← gate,← jump] at back'
  obtain ⟨tail,m4,out,a4,n4,out',d4,k,ls,rs⟩ := validationPair accept compute grant h g env other back.finish
    (.step left one ok resume) (.step right two ok' resume') after after' back.rights back'.rights back.live back'.live
  refine ⟨_,m4,out,a4,n4,out',d4,k,
    ⟨.more one ok resume.gate resume.jump ls.run,back.append ls.visit⟩,?_⟩
  have done := back'.append rs.visit
  rw [trace,gate,jump] at done ⊢
  exact ⟨.more two ok' resume'.gate resume'.jump rs.run,done⟩
termination_by v.blobs.size - i
decreasing_by omega

#print axioms validationPair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
