import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentResult
import Proofs.KzgVerifyCellKzgProofBatch.X86RowFailure

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix}
  {key : KZGCommitment} {x : Point}

open Crypto.KzgValidateG1.X86_64 (instructionBound)
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open Entrance.Blocks (Context)
open Crypto.X86_64 (Event)

structure Invoke (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix) (s : Cpu) : Prop where
  here : Here c l v t p s
  lt : p.size < v.commitments.size
  args : Body c .commitments (tested .commitments s)
  site : PointSite c.adx (target c.base) (launch (keyRow l v p) c (tested .commitments s)) c.auth

theorem Invoke.start (h : Invoke c l v t p s) :
    Start (keyRow l v p) c (tested .commitments s) := (h.here.enter h.lt h.args).2

theorem Invoke.input (h : Invoke c l v t p s) :
    Crypto.BlsG1Uncompress.X86_64.callerEncoded (launch (keyRow l v p) c (tested .commitments s)) = v.commitments[p.size]'h.lt := by
  have st := h.here.test.1
  exact encoded (proof := false) (m := p.keys.size) st.bind st.table.room.space
    st.table.room.ready st.table.data h.lt p.sizes.1 h.start

structure Visit (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix) (s : Cpu)
    (test args : List Event) (body : List Event) (u : Cpu) : Prop where
  invoke : Invoke c l v t p s
  length : test.length = 3
  guardPath : Path c s test (tested .commitments s)
  segment : Segment (keyRow l v p) c (tested .commitments s) args body u

theorem Invoke.paired {w z : Cpu}
    (h : Invoke c l v t p s) (g : Invoke c l v w p z)
    (same : stack t = stack w) :
    ∃ test args body u y, List.length body ≤ instructionBound c.adx ∧
      Visit c l v t p s test args body u ∧
      Visit c l v w p z test args body y := by
  have sp := congrArg Crypto.BlsMillerLoop.Stack.body same
  obtain ⟨log,left,right,len⟩ := h.here.cursor.paired g.here.cursor
    (h.here.state.bind.sp.trans (sp.trans g.here.state.bind.sp.symm))
  have eq := h.here.test.1.bind.sp.trans (sp.trans g.here.test.1.bind.sp.symm)
  obtain ⟨args,body,u,y,bound,l,r⟩ := h.start.pair
    (h.here.enter h.lt h.args).1 g.start eq h.site g.site (h.input.trans g.input.symm)
  exact ⟨_,_,_,_,_,bound,⟨h,len,left,l⟩,⟨g,len,right,r⟩⟩

#print axioms Invoke.start
#print axioms Invoke.input
#print axioms Invoke.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
