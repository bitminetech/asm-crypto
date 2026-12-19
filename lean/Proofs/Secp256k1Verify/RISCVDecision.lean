import Proofs.Secp256k1Verify.RISCVCrossing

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

attribute [local irreducible] initialKey request framed tested expected check

inductive Decision (base : BitVec 64) (t : CPU) (d : Request) (key : Option PointMul.Point) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | invalid (bad : key = none) : Decision base t d key [] t
  | valid {q body u} (good : key = some q) (steps : Computation base t d q body u) :
      Decision base t d key body u

variable {base ev data key} {s t u v : CPU}

theorem Decision.cost (h : Decision base t data key ev u) : ev.length ≤ 21116649 := by
  cases h with
  | invalid => exact Nat.zero_le _
  | valid _ p => exact p.cost

theorem Crossing.ready (c : Crossing base s t)
    (h : Decision base t (request s) (LiftX.lift (initialKey s)) ev u) :
    Ready base s u (expected s) ∧ Stable (framed s).mem u.mem (localSP s) 992 := by
  rw [expected_eq]
  cases h with
  | invalid bad =>
    rw [bad]
    exact ⟨c.reject bad,c.stable⟩
  | valid good steps =>
    rw [good,Option.map_some]
    have z := steps.result
    have k := z.same
    rw [c.stack] at k
    have same := c.stable.trans k
    have dest := z.output.trans c.output
    refine ⟨⟨⟨⟨c.owner.initial,z.stack.trans c.stack,
      c.owner.saved same,z.context.code,z.context.exec,c.owner.aligned⟩,z.pc,dest,?_⟩,z.flag⟩,same⟩
    rw [dest]
    exact c.owner.output_write same

theorem Crossing.paired (c : Crossing base s u) (e : Crossing base t v) (pub : PublicCall s t) :
    ∃ f g trace,
      Decision base u (request s) (LiftX.lift (initialKey s)) trace f ∧
      Decision base v (request t) (LiftX.lift (initialKey t)) trace g := by
  cases key : LiftX.lift (initialKey s) with
  | none => exact ⟨_,_,_,.invalid rfl,.invalid (by rw [← pub.key,key])⟩
  | some q =>
    have h := c.accept key
    have hit : LiftX.lift (initialKey t) = some q := by rw [← pub.key,key]
    have k := e.accept hit
    rw [pub.data] at h ⊢
    have st : u.reg 2 = v.reg 2 := by rw [c.stack,e.stack,localSP,localSP,pub.stack]
    obtain ⟨_,_,_,p,l⟩ := h.compute k st
    exact ⟨_,_,_,.valid rfl p,.valid hit l⟩


end Crypto.Secp256k1.Verify.RISCV64
