import Proofs.KzgVerifyBlobKzgProofBatch.X86Decoder

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)


open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Crypto.Kzg.BlobToPoly.X86_64 (BlobVerifierSite inputVector)
open Calculate (HashStart EvalStart Prepared PrefixRun prepareLog)

structure Parser (ctx : Context) (r : BlobRow) (b : Blob) (u : Cpu) : Prop where
  gate : Gate .commitment ctx.profile ctx.base ctx.adx ctx.auth u
  stack : u.regs.get .rsp = (ctx.stack + 8#64)
  start : Parse.Start r ctx.profile ctx.base ctx.adx ctx.auth (next .commitment ctx.base u)
  site : Parse.ParserGrant (Parse.target ctx.base)
    (Parse.launch ctx.profile ctx.base (next .commitment ctx.base u)) ctx.auth
  data : inputVector (n := 4096) (next .commitment ctx.base u).mem r.source.base = b
  away : (⟨PointArgs.sp (next .commitment ctx.base u) - 8#64,8⟩ : Region).Disjoint r.scratch

structure Hashing (ctx : Context) (l : Layout) (b : Blob) (c : Bytes48) (t : Cpu) where
  gate : Gate .parse ctx.profile ctx.base ctx.adx ctx.auth t
  stack : t.regs.get .rsp = (ctx.stack + 8#64)
  child : Authority
  ready : HashStart ctx.image l ctx.profile ctx.base ctx.stack b c ctx.adx ctx.auth child (next .parse ctx.base t)

variable {ctx : Context} {r : BlobRow} {l : Layout} {b : Blob} {c : Bytes48}
    {u v t z : Cpu} {which : Check}

theorem gateTrace (h : Gate which ctx.profile ctx.base ctx.adx ctx.auth u) (g : Gate which ctx.profile ctx.base ctx.adx ctx.auth v)
    :
    Reject.passLog which ctx.base u = Reject.passLog which ctx.base v := by
  unfold Reject.passLog
  rw [h.pc,g.pc]

theorem Parser.pair (h : Parser ctx r b u) (g : Parser ctx r b v) (valid : r.Valid) :
    ∃ args body t z,
      Parse.Stage r ctx.profile ctx.base ctx.adx ctx.auth (next .commitment ctx.base u) args body t ∧
      Parse.Stage r ctx.profile ctx.base ctx.adx ctx.auth (next .commitment ctx.base v) args body z ∧
      t.regs.get .rax = BlobToPoly.status (fields b) ∧ z.regs.get .rax = BlobToPoly.status (fields b) := by
  have eq : (next .commitment ctx.base u).regs.get .rsp = (next .commitment ctx.base v).regs.get .rsp := by
    exact h.stack.trans g.stack.symm
  obtain ⟨args,body,t,z,left,right⟩ := Parse.Stage.pair h.start g.start valid h.site g.site
    h.away g.away eq (h.data.trans g.data.symm)
  exact ⟨args,body,t,z,left,right,(left.post h.data).2.1.status,(right.post g.data).2.1.status⟩

theorem prepare_trace {eval : Bool} (h : Calculate.Start eval l ctx.profile ctx.base ctx.adx ctx.auth u)
    (g : Calculate.Start eval l ctx.profile ctx.base ctx.adx ctx.auth v) (stk : u.regs.get .rsp = v.regs.get .rsp) :
    prepareLog eval ctx.profile ctx.base u = prepareLog eval ctx.profile ctx.base v := by
  exact h.trace g stk

theorem Hashing.pair (h : Hashing ctx l b c u) (g : Hashing ctx l b c v) :
    ∃ t z es, Challenge.X86_64.BlobRun h.ready.invoke.invoke t es ∧
      Challenge.X86_64.BlobRun g.ready.invoke.invoke z es ∧
      prepareLog false ctx.profile ctx.base (next .parse ctx.base u) =
        prepareLog false ctx.profile ctx.base (next .parse ctx.base v) := by
  obtain ⟨t,z,es,left,right⟩ := h.ready.pair g.ready
  exact ⟨t,z,es,left,right,prepare_trace h.ready.start g.ready.start (h.stack.trans g.stack.symm)⟩

#print axioms gateTrace
#print axioms Parser.pair
#print axioms prepare_trace
#print axioms Hashing.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
