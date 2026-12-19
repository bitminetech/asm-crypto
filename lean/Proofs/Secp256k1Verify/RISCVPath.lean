import Proofs.Secp256k1Verify.RISCVDecision

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

attribute [local irreducible] initialKey request framed tested expected entrance runOps observations

/-- The trace covers the initial saves through the architecture's actual return. -/
inductive VerifyPath (base : BitVec 64) (s : CPU) : List (List Crypto.RISCV64.Access) → CPU → Prop where
  | done {t front body u}
      (entry : Invocation base s)
      (lift : Decoded base s front t)
      (decision : Decision base (tested t) (request s) (LiftX.lift (initialKey s)) body u) :
      VerifyPath base s (entrance s ++ front ++ observations keyGate t ++ body ++
        observations (finish (expected s)) u) (runOps (finish (expected s)) u)

def VerifyResult (s t : CPU) : Prop :=
  ∃ u, Completed (expected s) s u t ∧ Stable (framed s).mem u.mem (localSP s) 992

variable {base ev} {s t u v : CPU}

theorem VerifyPath.result (p : VerifyPath base s ev t) : VerifyResult s t := by
  cases p with
  | done entry lift decision =>
    obtain ⟨last,same⟩ := (entry.cross lift).ready decision
    exact ⟨_,last.run.2,same⟩

def stepBound := 24 + LiftX.RISCV64.stepBound + 2 + 21116649 + 17

theorem VerifyPath.bounded (p : VerifyPath base s ev t) :
    0 < ev.length ∧ ev.length ≤ stepBound := by
  cases p with
  | @done t front body u entry lift decision =>
    have e := entrance_cost s
    have k : (observations keyGate t).length ≤ 2 := by
      rw [PointMul.RISCV64.observations_length];decide +kernel
    simp only [List.length_append]
    refine ⟨by omega,?_⟩
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e.2 lift.cost) k)
      decision.cost) (finish_cost _ _)

theorem Invocation.paired (h : Invocation base s) (g : Invocation base t) (pub : PublicCall s t) :
    ∃ u v trace, VerifyPath base s trace u ∧ VerifyPath base t trace v := by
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

end Crypto.Secp256k1.Verify.RISCV64
