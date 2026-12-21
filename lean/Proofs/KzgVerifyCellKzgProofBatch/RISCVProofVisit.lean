import Proofs.KzgVerifyCellKzgProofBatch.RISCVProofHere

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch after)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (instructionBound scopeAt Event)
open Crypto.BlsMillerLoop (Stack)
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

structure Visit (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : CPU)
    (env : MemorySchedule (scopeAt (target c.base) (launch (row l v ps.length) c (tested .proofs s))).protected) (m : Machine)
    (test args : List (List Access)) (body : List Event) (f : Machine) (u : CPU) : Prop where
  invoke : Invoke c l v t p ys ps s
  length : test.length = 1
  guardPath : Path c s test (tested .proofs s)
  segment : Segment (row l v ps.length) c (tested .proofs s) env m args body f u

theorem Invoke.paired {w z : CPU} {m n : Machine}
    (h : Invoke c l v t p ys ps s) (g : Invoke c l v w p ys ps z)
    (same : stack t = stack w)
    (envS : MemorySchedule (scopeAt (target c.base) (launch (row l v ps.length) c (tested .proofs s))).protected)
    (envT : MemorySchedule (scopeAt (target c.base) (launch (row l v ps.length) c (tested .proofs z))).protected)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n)
    (stateS : StateAgrees m (launch (row l v ps.length) c (tested .proofs s)))
    (stateT : StateAgrees n (launch (row l v ps.length) c (tested .proofs z))) :
    ∃ test args body f j u y, List.length body ≤ instructionBound ∧
      Visit c l v t p ys ps s envS m test args body f u ∧
      Visit c l v w p ys ps z envT n test args body j y := by
  have sp := congrArg Crypto.BlsMillerLoop.Stack.body same
  obtain ⟨log,left,right,len⟩ := h.here.cursor.paired g.here.cursor
  have eq := h.here.test.1.bind.sp.trans (sp.trans g.here.test.1.bind.sp.symm)
  obtain ⟨args,body,f,j,u,y,bound,l,r⟩ := Start.pair (s := tested .proofs s) (t := tested .proofs z) (r := row l v ps.length) (c := c) (m := m) (n := n)
    h.valid h.start g.start eq h.site g.site (h.input.trans g.input.symm)
      envS envT boardS boardT stateS stateT
  exact ⟨log,args,body,f,j,u,y,bound,⟨h,len,left,l⟩,⟨g,len,right,r⟩⟩

theorem Visit.keep {env m test args body f} (h : Visit c l v t p ys ps s env m test args body f u) :
    Entrance.Arrays.Keep s (after (row l v ps.length) c (tested .proofs s) u) :=
  h.invoke.here.cursor.frame.1.trans (h.segment.saved h.invoke.start).1

theorem Visit.state {env m test args body f} (h : Visit c l v t p ys ps s env m test args body f u) :
    RowState l v t p ps.length (after (row l v ps.length) c (tested .proofs s) u) :=
  h.segment.stable (proof := true) (d := 0) h.invoke.start h.invoke.here.test.1 h.invoke.valid

theorem Visit.value {env m test args body f} (h : Visit c l v t p ys ps s env m test args body f u) :
    VerifyBlobKzgProof.PointResult
      (v.proofs[ps.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.proofs.symm))
      (row l v ps.length).output.base (after (row l v ps.length) c (tested .proofs s) u).mem (u.reg 10) := by
  have eq := PointRow.input_bytes h.invoke.here.test.1.table.data
    h.invoke.here.state.table.room.ready true h.invoke.lt 0
  have result := h.segment.retained h.invoke.start h.invoke.valid h.invoke.site
  rw [ProofRows.row,eq] at result
  exact result

theorem Visit.success {env m test args body f} {x : VerifyBlobKzgProofBatch.Point}
    (h : Visit c l v t p ys ps s env m test args body f u)
    (bytes : v.proofs[ps.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.proofs.symm) = y.bytes)
    (good : validateKzgG1Point y.bytes = .ok x) :
    u.reg 10 = 0 ∧ Checked l v p ys (ps ++ [y]) (after (row l v ps.length) c (tested .proofs s) u).mem := by
  have result := h.value
  rw [bytes] at result
  obtain ⟨zero,point⟩ := PointRow.success (r := row l v ps.length) good result
  have st := h.invoke.here.test.1
  exact ⟨zero,h.invoke.here.test.2.push st.table.room h.invoke.lt
    (h.invoke.start.impact (u := u) st.bind.sp) bytes good point⟩

theorem Visit.failure {env m test args body f} {e : EthLib.Cryptography.Kzg.KzgError}
    (h : Visit c l v t p ys ps s env m test args body f u)
    (bad : validateKzgG1Point
      (v.proofs[ps.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.proofs.symm)) = .error e) :
    u.reg 10 = 5 ∧ reference v = (14,none) :=
  ⟨PointRow.failure (r := row l v ps.length) bad h.value,
    h.invoke.here.data.rejected h.invoke.here.state.table.room.ready h.invoke.lt bad⟩

#print axioms Invoke.paired
#print axioms Visit.keep
#print axioms Visit.state
#print axioms Visit.value
#print axioms Visit.success
#print axioms Visit.failure
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
