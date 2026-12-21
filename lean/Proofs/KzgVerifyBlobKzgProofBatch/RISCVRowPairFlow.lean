import Proofs.KzgVerifyBlobKzgProofBatch.RISCVVisitRow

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
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Baseline (Region)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Validation (Sites gateTrace prepare_trace)
open Reject (next)
open Calculate (Body RowTrace PrefixRun)
variable {p : Validation.Context} {parent : BorrowScope} {clock tick : Nat}
    {child : Extension (records p parent)} {m n : Machine} {a d : CPU}
    {l : Layout} {proofs : Region} {b : Blob} {c proof : Bytes48}

def Visit.finish {ctx : Context} {child : Extension ctx} {env : Ambient ctx.parent}
    (_h : Visit ctx child env tick m s a e n t d) := tick + e.length

structure RowVisit (parent : BorrowScope) (p : Validation.Context)
    (child : Extension (records p parent)) (env : Ambient parent) (tick : Nat)
    (l : Layout) (proofs : Region) (b : Blob) (c proof : Bytes48) (m : Machine) (s a : CPU)
    (tr : RowTrace) (n : Machine) (u x : CPU) (check : Check) : Prop where
  body : Body p.image l proofs p.profile p.base p.stack b c proof s tr u check
  visit : Visit (records p parent) child env tick m s a tr.observations n u x

theorem rowPair
    (accept : Contains child (Decoder (records p parent)))
    (compute : Contains child (Computing (records p parent)))
    (key : PlacementAt (records p parent) (l.row.point l.commitments false) p.stack)
    (lastKey : PlacementAt (records p parent) (l.row.point proofs true) p.stack)
    (h : Sites parent clock p l proofs b c proof s)
    (g : Sites parent clock p l proofs b c proof t)
    (gr : Rights (records p parent) s) (gr' : Rights (records p parent) t)
    (env other : Ambient parent) (tick : Nat) (live : Live parent m s a) (live' : Live parent n t d) :
    ∃ tr i u x j v y check,
      RowVisit parent p child env tick l proofs b c proof m s a tr i u x check ∧
      RowVisit parent p child other tick l proofs b c proof n t d tr j v y check ∧
      u.reg 10 = v.reg 10 := by
  obtain ⟨first,point,m1,u,a1,n1,v,d1,one,two⟩ :=
    decode accept key h.key g.key gr gr' env other tick live live'
  by_cases good : Crypto.KzgValidateG1.status c = 0
  case neg =>
    refine ⟨_,m1,u,a1,n1,v,d1,_,⟨.commitment one.stage h.key.data (fun e => good (one.value.symm.trans e)),?_⟩,
      ⟨.commitment two.stage g.key.data (fun e => good (two.value.symm.trans e)),?_⟩,one.value.trans two.value.symm⟩
    · simpa only [Calculate.RowTrace.observations,nativeEvents,List.map_nil,List.append_nil] using one.visit
    · simpa only [Calculate.RowTrace.observations,nativeEvents,List.map_nil,List.append_nil] using two.visit
  have ok := one.value.trans good
  have ok' := two.value.trans good
  let pa := h.parse one.stage ok
  let pb := g.parse two.stage ok'
  have start : Parse.AfterPoint l.row p.profile p.base l.commitments s first point u := ⟨one.stage,pa.gate,ok⟩
  have start' : Parse.AfterPoint l.row p.profile p.base l.commitments t first point v := ⟨two.stage,pb.gate,ok'⟩
  have gate := gateTrace (ctx := p) pa.gate pb.gate
  obtain ⟨args,body,w,z,parser,parser',status,status'⟩ := pa.pair pb h.valid
  obtain ⟨m2,a2,front⟩ := parseVisit accept one.visit pa.gate ok parser
  obtain ⟨n2,d2,front'⟩ := parseVisit accept two.visit pb.gate ok' parser'
  by_cases parsed : BlobToPoly.status (fields b) = 0
  case neg =>
    refine ⟨_,m2,w,a2,n2,z,d2,_,⟨.parse start h.key.data parser pa.data (fun e => parsed (status.symm.trans e)),?_⟩,
      ?_,status.trans status'.symm⟩
    · simpa only [Calculate.RowTrace.observations,nativeEvents,List.map_nil,List.append_nil] using front
    · rw [gate]
      refine ⟨.parse start' g.key.data parser' pb.data (fun e => parsed (status'.symm.trans e)),?_⟩
      simpa only [Calculate.RowTrace.observations,nativeEvents,List.map_nil,List.append_nil] using front'
  let r := h.hash start parser (status.trans parsed)
  let q := g.hash start' parser' (status'.trans parsed)
  have before : PrefixRun l p.profile p.base b c s u w first point args body :=
    ⟨start,h.key.data,parser,pa.data,r.gate,status.trans parsed⟩
  have before' : PrefixRun l p.profile p.base b c t v z first point args body :=
    ⟨start',g.key.data,parser',pb.data,q.gate,status'.trans parsed⟩
  have gate' := gateTrace (ctx := p) r.gate q.gate
  obtain ⟨x,y,es,run,run',same⟩ := r.pair q
  let ev := h.eval before r run
  let ev' := g.eval before' q run'
  have same' := prepare_trace (ctx := p) ev.start ev'.start
  obtain ⟨_,_,digest⟩ := digestVisit compute front r.gate before.zero r.ready run ev.start
  obtain ⟨_,_,digest'⟩ := digestVisit compute front' q.gate before'.zero q.ready run' ev'.start
  simp only [Initial.records] at digest digest'
  rw [← gate,← gate',← same,← same'] at digest'
  have prep := ev.prepare before r run
  have prep' := ev'.prepare before' q run'
  obtain ⟨out,out',log,eval,eval',limit⟩ := prep.eval.pair prep'.eval env other
    digest.finish ev.inside ev'.inside digest.live digest'.live
  obtain ⟨_,_,result⟩ := ofEval compute digest.rights prep.eval.invoke eval
  obtain ⟨_,_,result'⟩ := ofEval compute digest'.rights prep'.eval.invoke eval'
  have lhs := digest.append result
  have rhs := digest'.append result'
  let left := h.last before r run ev eval.serial
  let right := g.last before' q run' ev' eval'.serial
  obtain ⟨last,check,m3,j,a3,n3,k,d3,endL,endR⟩ := decode accept lastKey left right result.rights result'.rights
    env other lhs.finish result.live result'.live
  refine ⟨_,m3,j,a3,n3,k,d3,_,⟨.proofPoint prep limit eval.serial endL.stage left.data,?_⟩,?_,
    endL.value.trans endR.value.symm⟩
  · simpa only [Calculate.RowTrace.observations,List.append_assoc] using lhs.append endL.visit
  · rw [gate,gate',same,same']
    have done := rhs.append endR.visit
    rw [gate,gate',same,same'] at done
    refine ⟨.proofPoint prep' limit eval'.serial endR.stage right.data,?_⟩
    simpa only [Calculate.RowTrace.observations,List.append_assoc] using done

#print axioms rowPair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
