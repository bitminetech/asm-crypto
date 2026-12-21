import Proofs.KzgVerifyCellKzgProofBatch.RISCVCommitmentResult
import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowFailure

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)

variable {c : Context} {l : Layout} {v : Input} {s t u : CPU} {p : Prefix}
  {key : KZGCommitment} {x : Point}

open Crypto.KzgValidateG1.RISCV64 (instructionBound scopeAt Event)
open Crypto.RISCV64 (MemorySchedule Access)
open Crypto.RISCV64.SailPort
open Entrance.Blocks (Path)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

structure Invoke (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) (s : CPU) : Prop where
  here : Here c l v t p s
  lt : p.size < v.commitments.size
  args : Body c .commitments (tested .commitments s)
  site : PointSite (target c.base) (launch (keyRow l v p) c (tested .commitments s))

theorem Invoke.start (h : Invoke c l v t p s) :
    Start (keyRow l v p) c (tested .commitments s) := (h.here.enter h.lt h.args).2

theorem Invoke.input (h : Invoke c l v t p s) :
    callerBytes (launch (keyRow l v p) c (tested .commitments s)) = v.commitments[p.size]'h.lt := by
  have st := h.here.test.1
  exact encoded (proof := false) (m := p.keys.size)
    st.table.room.ready st.table.data h.lt h.start

structure Visit (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) (s : CPU)
    (env : MemorySchedule (scopeAt (target c.base) (launch (keyRow l v p) c (tested .commitments s))).protected) (m : Machine)
    (test args : List (List Access)) (body : List Event) (f : Machine) (u : CPU) : Prop where
  invoke : Invoke c l v t p s
  length : test.length = 1
  guardPath : Path c s test (tested .commitments s)
  segment : Segment (keyRow l v p) c (tested .commitments s) env m args body f u

theorem Invoke.paired {w z : CPU} {m n : Machine}
    (h : Invoke c l v t p s) (g : Invoke c l v w p z)
    (same : stack t = stack w)
    (envS : MemorySchedule (scopeAt (target c.base) (launch (keyRow l v p) c (tested .commitments s))).protected)
    (envT : MemorySchedule (scopeAt (target c.base) (launch (keyRow l v p) c (tested .commitments z))).protected)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n)
    (stateS : StateAgrees m (launch (keyRow l v p) c (tested .commitments s)))
    (stateT : StateAgrees n (launch (keyRow l v p) c (tested .commitments z))) :
    ∃ test args body f j u y, List.length body ≤ instructionBound ∧
      Visit c l v t p s envS m test args body f u ∧
      Visit c l v w p z envT n test args body j y := by
  have sp := congrArg Crypto.BlsMillerLoop.Stack.body same
  obtain ⟨log,left,right,len⟩ := h.here.cursor.paired g.here.cursor
  have eq := h.here.test.1.bind.sp.trans (sp.trans g.here.test.1.bind.sp.symm)
  obtain ⟨args,body,f,j,u,y,bound,l,r⟩ := Start.pair (s := tested .commitments s) (t := tested .commitments z) (r := keyRow l v p) (c := c) (m := m) (n := n)
    (h.here.enter h.lt h.args).1 h.start g.start eq h.site g.site (h.input.trans g.input.symm)
      envS envT boardS boardT stateS stateT
  exact ⟨log,args,body,f,j,u,y,bound,⟨h,len,left,l⟩,⟨g,len,right,r⟩⟩

#print axioms Invoke.start
#print axioms Invoke.input
#print axioms Invoke.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
