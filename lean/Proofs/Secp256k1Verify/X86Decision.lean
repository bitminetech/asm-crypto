import Proofs.Secp256k1Verify.X86Crossing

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

attribute [local irreducible] initialKey request framed tested expected check

inductive Decision (base : BitVec 64) (a : Authority) (t : Cpu) (d : Request) (key : Option PointMul.Point) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | invalid (bad : key = none) : Decision base a t d key [] t
  | valid {q body u} (good : key = some q) (steps : Computation base a t d q body u) :
      Decision base a t d key body u

variable {base a b ev data key} {s t u v : Cpu}

theorem Decision.cost (h : Decision base a t data key ev u) : ev.length ≤ 21116649 := by
  cases h with
  | invalid => exact Nat.zero_le _
  | valid _ p => exact p.cost

theorem Crossing.ready (c : Crossing base a s t)
    (h : Decision base a t (request s) (LiftX.lift (initialKey s)) ev u) :
    Ready base a s u (expected s) ∧ Stable (byteView (framed s).mem) (byteView u.mem) (localSP s) 920 := by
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
    refine ⟨⟨⟨⟨c.owner.initial,z.stack.trans c.stack,z.live,
      c.owner.saved same,z.context.code⟩,z.pc,dest,?_⟩,z.flag⟩,same⟩
    rw [dest]
    exact c.owner.writable

theorem Crossing.paired (c : Crossing base a s u) (e : Crossing base b t v) (pub : PublicCall s t) :
    ∃ f g trace,
      Decision base a u (request s) (LiftX.lift (initialKey s)) trace f ∧
      Decision base b v (request t) (LiftX.lift (initialKey t)) trace g := by
  cases key : LiftX.lift (initialKey s) with
  | none => exact ⟨_,_,_,.invalid rfl,.invalid (by rw [← pub.key,key])⟩
  | some q =>
    have h := c.accept key
    have hit : LiftX.lift (initialKey t) = some q := by rw [← pub.key,key]
    have k := e.accept hit
    rw [pub.data] at h ⊢
    have st : u.regs.get .rsp = v.regs.get .rsp := by rw [c.stack,e.stack,localSP,localSP,pub.stack]
    obtain ⟨_,_,_,p,l⟩ := h.compute k st
    exact ⟨_,_,_,.valid rfl p,.valid hit l⟩


end Crypto.Secp256k1.Verify.X86_64
