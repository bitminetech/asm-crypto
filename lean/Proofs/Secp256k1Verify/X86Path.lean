import Proofs.Secp256k1Verify.X86Decision

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

attribute [local irreducible] initialKey request framed tested expected entrance runOps parentTrace

/-- The trace covers the initial saves through the architecture's actual return. -/
inductive VerifyPath (base : BitVec 64) (a : Authority) (s : Cpu) : List Crypto.X86_64.Event → Cpu → Prop where
  | done {t front body u}
      (entry : Invocation base a s)
      (lift : Decoded base a s front t)
      (decision : Decision base a (tested t) (request s) (LiftX.lift (initialKey s)) body u) :
      VerifyPath base a s (entrance s ++ front ++ parentTrace keyGate t ++ body ++
        parentTrace (finish (expected s)) u) (runOps (finish (expected s)) u)

def VerifyResult (s t : Cpu) : Prop :=
  ∃ u, Completed (expected s) s u t ∧ Stable (byteView (framed s).mem) (byteView u.mem) (localSP s) 920

variable {base a b ev} {s t u v : Cpu}

theorem VerifyPath.result (p : VerifyPath base a s ev t) : VerifyResult s t := by
  cases p with
  | done entry lift decision =>
    obtain ⟨last,same⟩ := (entry.cross lift).ready decision
    exact ⟨_,last.run.2,same⟩

def stepBound := 24 + LiftX.X86_64.stepBound + 2 + 21116649 + 17

theorem VerifyPath.bounded (p : VerifyPath base a s ev t) :
    0 < ev.length ∧ ev.length ≤ stepBound := by
  cases p with
  | @done t front body u entry lift decision =>
    have e := entrance_cost s
    have k : (parentTrace keyGate t).length ≤ 2 := by
      rw [ECDH.X86_64.parent_trace_length];decide +kernel
    simp only [List.length_append]
    refine ⟨by omega,?_⟩
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e.2 lift.cost) k)
      decision.cost) (finish_cost _ _)

theorem Invocation.paired (h : Invocation base a s) (g : Invocation base b t) (pub : PublicCall s t) :
    ∃ u v trace, VerifyPath base a s trace u ∧ VerifyPath base b t trace v := by
  obtain ⟨u,v,front,l,r⟩ := h.toDecodeStart.paired g.toDecodeStart pub.stack pub.input pub.key
  have x := h.cross l
  have y := g.cross r
  obtain ⟨m,n,body,left,right⟩ := x.paired y pub
  have beginEq := h.toLaunch.public g.toLaunch pub.stack
  have testEq := (h.keyStart l).public (g.keyStart r)
  have z := (x.ready left).1
  have w := (y.ready right).1
  rw [pub.value] at z
  have endEq := z.public w pub.stack pub.output
  refine ⟨_,runOps (finish (expected t)) n,_,.done h l left,?_⟩
  rw [beginEq,testEq,pub.value,endEq]
  exact .done g r right

end Crypto.Secp256k1.Verify.X86_64
