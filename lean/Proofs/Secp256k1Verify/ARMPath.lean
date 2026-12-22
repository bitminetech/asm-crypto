import Proofs.Secp256k1Verify.ARMDecision

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

attribute [local irreducible] initialKey request framed tested expected entrance runDecoded decodedEvents

/-- The trace covers the initial saves through the architecture's actual return. -/
inductive VerifyPath (base : BitVec 64) (s : State) : List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | done {t front body u}
      (entry : Invocation base s)
      (lift : Decoded base s front t)
      (decision : Decision base (tested t) (request s) (LiftX.lift (initialKey s)) body u) :
      VerifyPath base s (entrance s ++ front ++ decodedEvents keyGate t ++ body ++
        decodedEvents (finish (expected s)) u) (runDecoded (finish (expected s)) u)

def VerifyResult (s t : State) : Prop :=
  ∃ u, Completed (expected s) s u t ∧ Stable (framed s).mem u.mem (localSP s) 928

variable {base ev} {s t u v : State}

theorem VerifyPath.result (p : VerifyPath base s ev t) : VerifyResult s t := by
  cases p with
  | done entry lift decision =>
    obtain ⟨last,same⟩ := (entry.cross lift).ready decision
    exact ⟨_,last.run.2,same⟩

def stepBound := 24 + LiftX.ARM64.stepBound + 2 + 21116649 + 17

theorem VerifyPath.bounded (p : VerifyPath base s ev t) :
    0 < ev.length ∧ ev.length ≤ stepBound := by
  cases p with
  | @done t front body u entry lift decision =>
    have e := entrance_cost s
    have k : (decodedEvents keyGate t).length ≤ 2 := by
      rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel
    simp only [List.length_append]
    refine ⟨by omega,?_⟩
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e.2 lift.cost) k)
      decision.cost) (finish_cost _ _)

theorem Decoded.status {es} (p : Decoded base s ev u) (d : Decoded base t es v)
    (pub : PublicCall s t) : u.readReg64 .x0 = v.readReg64 .x0 := by
  have a := p.result.test
  have b := d.result.test
  rw [pub.key] at a
  cases h : LiftX.lift (initialKey t) with
  | none =>
    rw [h,decodedValue] at a b
    exact a.trans b.symm
  | some q =>
    rw [h,decodedValue] at a b
    exact a.1.trans b.1.symm

theorem Invocation.paired (h : Invocation base s) (g : Invocation base t) (pub : PublicCall s t) :
    ∃ u v trace, VerifyPath base s trace u ∧ VerifyPath base t trace v := by
  obtain ⟨u,v,front,l,r⟩ := h.toDecodeStart.paired g.toDecodeStart pub.stack pub.input pub.key
  have x := h.cross l
  have y := g.cross r
  obtain ⟨m,n,body,left,right⟩ := x.paired y pub
  have beginEq := h.toLaunch.public g.toLaunch pub.stack
  have testEq := (h.keyStart l).public (g.keyStart r)
    (by rw [l.result.stack,r.result.stack,localSP,localSP,pub.stack]) (l.status r pub)
  have z := (x.ready left).1
  have w := (y.ready right).1
  rw [pub.value] at z
  have endEq := z.public w pub.stack pub.output pub.link
  refine ⟨_,runDecoded (finish (expected t)) n,_,.done h l left,?_⟩
  rw [beginEq,testEq,pub.value,endEq]
  exact .done g r right

end Crypto.Secp256k1.Verify.ARM64
