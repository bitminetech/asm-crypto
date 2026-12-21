import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationTrace

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

variable {xs reset : List Event} {j : Commitments.Journal} {cs : Cells.Log}

theorem ParsedCells.paired (left : ParsedCells c l v t xs j p reset cs ys s)
    (right : ParsedCells c l v w xs j p reset cs ys z)
    (a : Resources c l v t) (b : Resources c l v w) (same : stack t = stack w)
    (prior : xs.length + j.length + reset.length + cs.length ≤
      5 * v.indices.length + 106 + v.commitments.size * Commitments.allowance c v.commitments.size +
        v.commitments.size * Cells.allowance) :
    ∃ trace route u q, Trace.length trace ≤ budget c v ∧
      Run c l v t trace route u ∧ Run c l v w trace route q := by
  obtain ⟨start,one,two,k⟩ := (left.restart a).paired (right.restart b)
      (left.completed.state.bind.sp.trans
        ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans right.completed.state.bind.sp.symm))
  have len : start.length = 1 := k
  obtain ⟨pr,ps,u,q,n,hl,r⟩ := (a.proofs left).paired (b.proofs right) same
    (left.first a) (right.first b)
  refine ⟨.proofs xs j reset cs start pr,.proofs p ys ps,u,q,?_,
    .proofs left one hl,.proofs right two r⟩
  simp only [Trace.length,budget,len]
  omega

theorem Keys.paired (left : Keys c l v t xs j p s) (right : Keys c l v w xs j p z)
    (a : Resources c l v t) (b : Resources c l v w) (same : stack t = stack w)
    (prior : xs.length + j.length ≤
      5 * v.indices.length + 102 + v.commitments.size * Commitments.allowance c v.commitments.size) :
    ∃ trace route u q, Trace.length trace ≤ budget c v ∧
      Run c l v t trace route u ∧ Run c l v w trace route q := by
  obtain ⟨reset,one,two,k⟩ := (left.restart a).paired (right.restart b)
      (left.completed.state.bind.sp.trans
        ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans right.completed.state.bind.sp.symm))
  have len : reset.length = 1 := k
  obtain ⟨cs,parsed,u,q,n,hl,r⟩ := (a.cells left).paired (b.cells right) same
    (left.first a) (right.first b)
  cases parsed with
  | none =>
    refine ⟨.cells xs j reset cs,.cellError,u,q,?_,.cells left one hl,.cells right two r⟩
    simp only [Trace.length,budget,len]
    omega
  | some ys =>
    have first : ParsedCells c l v t xs j p reset cs ys u := ⟨s,left,one,hl⟩
    have second : ParsedCells c l v w xs j p reset cs ys q := ⟨z,right,two,r⟩
    exact first.paired second a b same (by omega)

theorem Start.paired (left : Start c l v t xs s) (right : Start c l v w xs z)
    (a : Resources c l v t) (b : Resources c l v w) (same : stack t = stack w)
    (prior : xs.length ≤ 5 * v.indices.length + 99) :
    ∃ trace route u q, Trace.length trace ≤ budget c v ∧
      Run c l v t trace route u ∧ Run c l v w trace route q := by
  obtain ⟨j,parsed,u,q,n,hl,r⟩ := (a.commitments left).paired (b.commitments right) same
    (left.active a) (right.active b)
  cases parsed with
  | none =>
    refine ⟨.keys xs j,.commitmentError,u,q,?_,.keys left hl,.keys right r⟩
    simp only [Trace.length,budget]
    omega
  | some p =>
    have first : Keys c l v t xs j p u := ⟨s,left,hl⟩
    have second : Keys c l v w xs j p q := ⟨z,right,r⟩
    exact first.paired second a b same (by omega)

theorem Resources.paired (a : Resources c l v s) (b : Resources c l v t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ trace route u q, Trace.length trace ≤ budget c v ∧
      Run c l v s trace route u ∧ Run c l v t trace route q := by
  obtain ⟨u,q,xs,left,right,len,route⟩ := a.screen.paired b.screen sp
  rcases route with ⟨l,r⟩ | ⟨l,r⟩
  · refine ⟨.screen xs,.returned,u,q,?_,.early left l,.early right r⟩
    simp only [Trace.length,budget]
    omega
  · have same : stack s = stack t := by rw [stack,stack,sp]
    exact Start.paired ⟨left,l⟩ ⟨right,r⟩ a b same (by omega)

#print axioms ParsedCells.paired
#print axioms Keys.paired
#print axioms Start.paired
#print axioms Resources.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
