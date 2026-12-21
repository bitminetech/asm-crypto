import Proofs.KzgVerifyCellKzgProofBatch.RISCVScreenFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCellFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVKeyLoopFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVProofLoopFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Validation (Trace Run Resources ParsedCells Keys Start budget)
open Entrance (stack)
variable {env other : Ambient ctx.parent} {tick : Nat} {m n : Machine} {x y z : CPU}
variable {xs reset : List (List Access)} {j : Commitments.Journal} {cs : Cells.Log}

theorem validateParsedCells (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (left : ParsedCells ctx.place l v t xs j p reset cs ys s)
    (right : ParsedCells ctx.place l v w xs j p reset cs ys z)
    (a : Resources ctx.place l v t) (b : Resources ctx.place l v w) (same : stack t = stack w)
    (path : Together ctx child env other tick m t x n w y (nativeEvents xs ++ journal j ++ nativeEvents reset ++ rows nativeEvents cs) s z)
    (prior : xs.length + j.length + reset.length + cs.length ≤
      5 * v.indices.length + 106 + v.commitments.size * Commitments.allowance ctx.place v.commitments.size +
        v.commitments.size * Cells.allowance) :
    ∃ trace route u q, Trace.length trace ≤ budget ctx.place v ∧
      Run ctx.place l v t trace route u ∧ Run ctx.place l v w trace route q ∧
      Together ctx child env other tick m t x n w y trace.events u q := by
  obtain ⟨start,one,two,k⟩ := (left.restart).paired (right.restart)
  have len : start.length = 1 := k
  obtain ⟨_,_,_,_,va,vb⟩ := path.finish one two
  obtain ⟨pr,ps,u,q,n,hl,r,both⟩ := proofLoop accept cover (a.proofs left) (b.proofs right) same
    left.first right.first va.rights vb.rights env other _ va.live vb.live
  refine ⟨.proofs xs j reset cs start pr,.proofs p ys ps,u,q,?_,
    .proofs left one hl,.proofs right two r,Together.append va vb both⟩
  simp only [Trace.length,budget,len]
  omega

theorem validateKeys (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (left : Keys ctx.place l v t xs j p s) (right : Keys ctx.place l v w xs j p z)
    (a : Resources ctx.place l v t) (b : Resources ctx.place l v w) (same : stack t = stack w)
    (path : Together ctx child env other tick m t x n w y (nativeEvents xs ++ journal j) s z)
    (prior : xs.length + j.length ≤
      5 * v.indices.length + 102 + v.commitments.size * Commitments.allowance ctx.place v.commitments.size) :
    ∃ trace route u q, Trace.length trace ≤ budget ctx.place v ∧
      Run ctx.place l v t trace route u ∧ Run ctx.place l v w trace route q ∧
      Together ctx child env other tick m t x n w y trace.events u q := by
  obtain ⟨reset,one,two,k⟩ := (left.restart).paired (right.restart)
  have len : reset.length = 1 := k
  obtain ⟨cs,parsed,u,q,n,hl,r⟩ := (a.cells left).paired (b.cells right) same
    (left.first) (right.first)
  obtain ⟨_,_,_,_,va,vb⟩ := path.finish one two
  obtain ⟨_,_,ra⟩ := va.follow (cells accept va.rights hl)
  obtain ⟨_,_,rb⟩ := vb.follow (cells accept vb.rights r)
  cases parsed with
  | none =>
    refine ⟨.cells xs j reset cs,.cellError,u,q,?_,.cells left one hl,.cells right two r,_,_,_,_,ra,rb⟩
    simp only [Trace.length,budget,len]
    omega
  | some ys =>
    have first : ParsedCells ctx.place l v t xs j p reset cs ys u := ⟨s,left,one,hl⟩
    have second : ParsedCells ctx.place l v w xs j p reset cs ys q := ⟨z,right,two,r⟩
    exact validateParsedCells accept cover first second a b same ⟨_,_,_,_,ra,rb⟩ (by omega)

theorem validateStart (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (left : Start ctx.place l v t xs s) (right : Start ctx.place l v w xs z)
    (a : Resources ctx.place l v t) (b : Resources ctx.place l v w) (same : stack t = stack w)
    (path : Together ctx child env other tick m t x n w y (nativeEvents xs) s z)
    (prior : xs.length ≤ 5 * v.indices.length + 99) :
    ∃ trace route u q, Trace.length trace ≤ budget ctx.place v ∧
      Run ctx.place l v t trace route u ∧ Run ctx.place l v w trace route q ∧
      Together ctx child env other tick m t x n w y trace.events u q := by
  obtain ⟨_,_,_,_,va,vb⟩ := path
  obtain ⟨j,parsed,u,q,n,hl,r,both⟩ := keyLoop accept cover (a.commitments left) (b.commitments right) same
    (left.active a) (right.active b) va.rights vb.rights env other _ va.live vb.live
  cases parsed with
  | none =>
    refine ⟨.keys xs j,.commitmentError,u,q,?_,.keys left hl,.keys right r,Together.append va vb both⟩
    simp only [Trace.length,budget]
    omega
  | some p =>
    have first : Keys ctx.place l v t xs j p u := ⟨s,left,hl⟩
    have second : Keys ctx.place l v w xs j p q := ⟨z,right,r⟩
    exact validateKeys accept cover first second a b same (Together.append va vb both) (by omega)

theorem validateResources (accept : Contains child (Decoder ctx)) (cover : PointAccess ctx)
    (a : Resources ctx.place l v s) (b : Resources ctx.place l v t)
    (g : Rights ctx s) (h : Rights ctx t) (ia : IndexImage v s) (it : IndexImage v t)
    (env other : Ambient ctx.parent) (tick : Nat) (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y)
    (sp : s.reg 2 = t.reg 2) :
    ∃ trace route u q, Trace.length trace ≤ budget ctx.place v ∧
      Run ctx.place l v s trace route u ∧ Run ctx.place l v t trace route q ∧
      Together ctx child env other tick m s x n t y trace.events u q := by
  obtain ⟨u,q,xs,left,right,len,route⟩ := a.screen.paired b.screen sp
  obtain ⟨_,_,va⟩ := (screen accept g ia left).visit env tick lx
  obtain ⟨_,_,vb⟩ := (screen accept h it right).visit other tick ly
  rcases route with ⟨l,r⟩ | ⟨l,r⟩
  · refine ⟨.screen xs,.returned,u,q,?_,.early left l,.early right r,_,_,_,_,va,vb⟩
    simp only [Trace.length,budget]
    omega
  · have same : stack s = stack t := by rw [stack,stack,sp]
    exact validateStart accept cover ⟨left,l⟩ ⟨right,r⟩ a b same ⟨_,_,_,_,va,vb⟩ (by omega)


#print axioms validateParsedCells
#print axioms validateKeys
#print axioms validateStart
#print axioms validateResources
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
