import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecoder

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

structure Parser (ctx : Context) (r : BlobRow) (b : Blob) (u : CPU) : Prop where
  gate : Gate .commitment ctx.profile ctx.base u
  stack : u.reg 2#5 = ctx.stack
  start : Parse.Start r ctx.profile ctx.base (next .commitment ctx.base u)
  site : BlobVerifierSite (Parse.target ctx.base)
    (Parse.launch ctx.profile ctx.base (next .commitment ctx.base u))
  data : inputVector (n := 4096) (next .commitment ctx.base u).mem r.source.base = b

structure Hashing (ctx : Context) (l : Layout) (b : Blob) (c : Bytes48) (t : CPU) where
  gate : Gate .parse ctx.profile ctx.base t
  stack : t.reg 2#5 = ctx.stack
  ready : HashStart ctx.image l ctx.profile ctx.base ctx.stack b c (next .parse ctx.base t)

variable {ctx : Context} {r : BlobRow} {l : Layout} {b : Blob} {c : Bytes48}
    {u v t z : CPU} {which : Check}

theorem gateTrace (h : Gate which ctx.profile ctx.base u) (g : Gate which ctx.profile ctx.base v)
    :
    Reject.passLog which ctx.base u = Reject.passLog which ctx.base v := by
  unfold Reject.passLog
  rw [h.pc,g.pc]

theorem Parser.pair (h : Parser ctx r b u) (g : Parser ctx r b v) (valid : r.Valid) :
    ∃ args body t z,
      Parse.Stage r ctx.profile ctx.base (next .commitment ctx.base u) args body t ∧
      Parse.Stage r ctx.profile ctx.base (next .commitment ctx.base v) args body z ∧
      t.reg 10#5 = BlobToPoly.status (fields b) ∧ z.reg 10#5 = BlobToPoly.status (fields b) := by
  have eq : (next .commitment ctx.base u).reg 2#5 = (next .commitment ctx.base v).reg 2#5 := by
    exact h.stack.trans g.stack.symm
  obtain ⟨args,body,t,z,left,right⟩ := Parse.Stage.pair h.start g.start valid h.site g.site
    eq (h.data.trans g.data.symm)
  exact ⟨args,body,t,z,left,right,(left.post h.data).2.1.status,(right.post g.data).2.1.status⟩

theorem prepare_trace {eval : Bool} (h : Calculate.Start eval l ctx.profile ctx.base u)
    (g : Calculate.Start eval l ctx.profile ctx.base v) :
    prepareLog eval ctx.profile ctx.base u = prepareLog eval ctx.profile ctx.base v := by
  exact h.trace g

theorem Hashing.pair (h : Hashing ctx l b c u) (g : Hashing ctx l b c v) :
    ∃ t z es, Challenge.RISCV64.BlobRun h.ready.invoke.invoke t es ∧
      Challenge.RISCV64.BlobRun g.ready.invoke.invoke z es ∧
      prepareLog false ctx.profile ctx.base (next .parse ctx.base u) =
        prepareLog false ctx.profile ctx.base (next .parse ctx.base v) := by
  obtain ⟨t,z,es,left,right⟩ := h.ready.pair g.ready
  exact ⟨t,z,es,left,right,prepare_trace h.ready.start g.ready.start⟩

#print axioms gateTrace
#print axioms Parser.pair
#print axioms prepare_trace
#print axioms Hashing.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
