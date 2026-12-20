import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecoder

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)


open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Crypto.Kzg.BlobToPoly.ARM64 (BlobVerifierSite inputVector)
open Calculate (HashStart EvalStart Prepared PrefixRun prepareLog)

structure Parser (ctx : Context) (r : BlobRow) (b : Blob) (u : State) : Prop where
  gate : Gate .commitment ctx.profile ctx.base u
  stack : u.sp = ctx.stack
  start : Parse.Start r ctx.profile ctx.base (next .commitment ctx.base u)
  site : BlobVerifierSite (Parse.target ctx.base)
    (Parse.launch ctx.profile ctx.base (next .commitment ctx.base u))
  data : inputVector (n := 4096) (next .commitment ctx.base u).mem r.source.base = b

structure Hashing (ctx : Context) (l : Layout) (b : Blob) (c : Bytes48) (t : State) where
  gate : Gate .parse ctx.profile ctx.base t
  stack : t.sp = ctx.stack
  ready : HashStart ctx.image l ctx.profile ctx.base ctx.stack b c (next .parse ctx.base t)

variable {ctx : Context} {r : BlobRow} {l : Layout} {b : Blob} {c : Bytes48}
    {u v t z : State} {which : Check}

theorem gateTrace (h : Gate which ctx.profile ctx.base u) (g : Gate which ctx.profile ctx.base v)
    (stk : u.sp = v.sp) :
    Reject.passLog which ctx.base u = Reject.passLog which ctx.base v := by
  unfold Reject.passLog
  rw [h.pc,g.pc,stk]

theorem Parser.pair (h : Parser ctx r b u) (g : Parser ctx r b v) (valid : r.Valid) :
    ∃ args body t z,
      Parse.Stage r ctx.profile ctx.base (next .commitment ctx.base u) args body t ∧
      Parse.Stage r ctx.profile ctx.base (next .commitment ctx.base v) args body z ∧
      t.readReg64 .x0 = BlobToPoly.status (fields b) ∧ z.readReg64 .x0 = BlobToPoly.status (fields b) := by
  have eq : (next .commitment ctx.base u).sp = (next .commitment ctx.base v).sp := by
    exact h.stack.trans g.stack.symm
  obtain ⟨args,body,t,z,left,right⟩ := Parse.Stage.pair h.start g.start valid h.site g.site
    eq (h.data.trans g.data.symm)
  exact ⟨args,body,t,z,left,right,(left.post h.data).2.1.status,(right.post g.data).2.1.status⟩

theorem prepare_trace {eval : Bool} (h : Calculate.Start eval l ctx.profile ctx.base u)
    (g : Calculate.Start eval l ctx.profile ctx.base v) (stk : u.sp = v.sp) :
    prepareLog eval ctx.profile ctx.base u = prepareLog eval ctx.profile ctx.base v := by
  obtain ⟨fst,ev,last⟩ := h.trace g stk
  unfold prepareLog
  rw [fst,ev,last]

theorem Hashing.pair (h : Hashing ctx l b c u) (g : Hashing ctx l b c v) :
    ∃ t z es, Challenge.ARM64.BlobRun h.ready.invoke.invoke t es ∧
      Challenge.ARM64.BlobRun g.ready.invoke.invoke z es ∧
      prepareLog false ctx.profile ctx.base (next .parse ctx.base u) =
        prepareLog false ctx.profile ctx.base (next .parse ctx.base v) := by
  obtain ⟨t,z,es,left,right⟩ := h.ready.pair g.ready
  exact ⟨t,z,es,left,right,prepare_trace h.ready.start g.ready.start (h.stack.trans g.stack.symm)⟩

#print axioms gateTrace
#print axioms Parser.pair
#print axioms prepare_trace
#print axioms Hashing.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
