import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowMiddle

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)


open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Crypto.Kzg.BlobToPoly.RISCV64 (BlobVerifierSite inputVector)
open Calculate (HashStart EvalStart Prepared PrefixRun prepareLog)


open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
variable {parent : Crypto.Baseline.BorrowScope} {tick : Nat}


structure Sites (parent : Crypto.Baseline.BorrowScope) (tick : Nat) (ctx : Context) (l : Layout) (proofs : Region)
    (b : Blob) (c proof : Bytes48) (s : CPU) where
  valid : l.row.Valid
  key : Validate.Decoder (l.row.point l.commitments false) ctx.profile ctx.base ctx.stack c s
  parse : ∀ {first point u},
    Validate.Stage (l.row.point l.commitments false) ctx.profile ctx.base s first point u →
    u.reg 10#5 = 0 → Parser ctx l.row b u
  hash : ∀ {first point u args body t},
    Parse.AfterPoint l.row ctx.profile ctx.base l.commitments s first point u →
    Parse.Stage l.row ctx.profile ctx.base (next .commitment ctx.base u) args body t →
    t.reg 10#5 = 0 → Hashing ctx l b c t
  eval : ∀ {u t first point args body},
    PrefixRun l ctx.profile ctx.base b c s u t first point args body →
    ∀ (h : Hashing ctx l b c t) {hashed es},
    Challenge.RISCV64.BlobRun h.ready.invoke.invoke hashed es →
    Evaluator parent tick ctx l hashed
  last : ∀ {u t first point args body hashed es},
    ∀ (front : PrefixRun l ctx.profile ctx.base b c s u t first point args body)
      (h : Hashing ctx l b c t) (run : Challenge.RISCV64.BlobRun h.ready.invoke.invoke hashed es)
      (e : Evaluator parent tick ctx l hashed) {evaluated log},
    Evaluate.RISCV64.BlobRun (e.prepare front h run).eval.invoke.invoke evaluated log →
    Validate.Decoder (l.row.point proofs true) ctx.profile ctx.base ctx.stack proof evaluated

variable {ctx : Context} {l : Layout} {proofs : Region} {b : Blob} {c proof : Bytes48}
    {s d : CPU}

theorem Sites.pair (h : Sites parent tick ctx l proofs b c proof s)
    (g : Sites parent tick ctx l proofs b c proof d) :
    ∃ row u v which, Body ctx.image l proofs ctx.profile ctx.base ctx.stack b c proof s row u which ∧
      Body ctx.image l proofs ctx.profile ctx.base ctx.stack b c proof d row v which ∧
      u.reg 10#5 = v.reg 10#5 := by
  obtain ⟨first,point,u,v,a,a',one,one'⟩ := h.key.pair g.key
  by_cases good : Crypto.KzgValidateG1.status c = 0
  case neg =>
    exact ⟨_,u,v,_,.commitment a h.key.data (fun eq => good (one.symm.trans eq)),
      .commitment a' g.key.data (fun eq => good (one'.symm.trans eq)),one.trans one'.symm⟩
  have ok := one.trans good
  have ok' := one'.trans good
  let p := h.parse a ok
  let q := g.parse a' ok'
  have start : Parse.AfterPoint l.row ctx.profile ctx.base l.commitments s first point u := ⟨a,p.gate,ok⟩
  have start' : Parse.AfterPoint l.row ctx.profile ctx.base l.commitments d first point v := ⟨a',q.gate,ok'⟩
  have gate := gateTrace p.gate q.gate
  obtain ⟨args,body,t,z,parser,other,two,two'⟩ := p.pair q h.valid
  by_cases parsed : BlobToPoly.status (fields b) = 0
  case neg =>
    refine ⟨_,t,z,_,.parse start h.key.data parser p.data (fun eq => parsed (two.symm.trans eq)),?_,
      two.trans two'.symm⟩
    rw [gate]
    exact .parse start' g.key.data other q.data (fun eq => parsed (two'.symm.trans eq))
  let r := h.hash start parser (two.trans parsed)
  let w := g.hash start' other (two'.trans parsed)
  have before : PrefixRun l ctx.profile ctx.base b c s u t first point args body :=
    ⟨start,h.key.data,parser,p.data,r.gate,two.trans parsed⟩
  have before' : PrefixRun l ctx.profile ctx.base b c d v z first point args body :=
    ⟨start',g.key.data,other,q.data,w.gate,two'.trans parsed⟩
  have gate' := gateTrace r.gate w.gate
  obtain ⟨x,y,es,hash,hash',same⟩ := r.pair w
  let e := h.eval before r hash
  let f := g.eval before' w hash'
  obtain ⟨out,out',log,eval,eval',limit,same'⟩ := e.pair f before before' r w hash hash'
  let left := h.last before r hash e eval
  let right := g.last before' w hash' f eval'
  obtain ⟨last,check,j,k,proofRun,proofRun',three,three'⟩ := left.pair right
  refine ⟨_,j,k,_,.proofPoint (e.prepare before r hash) limit eval proofRun left.data,?_,three.trans three'.symm⟩
  rw [gate,gate',same,same']
  exact .proofPoint (f.prepare before' w hash') limit eval' proofRun' right.data

#print axioms Sites.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
