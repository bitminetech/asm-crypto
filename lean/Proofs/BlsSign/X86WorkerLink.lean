import Proofs.BlsSign.X86Materials
import Proofs.BlsHashToG2Point.X86Leave

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsHashToG2Point.X86_64.Stages (ReturnSlot callerLink)
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

theorem Worker.link (h : Worker l msg dst a t) (room : Space l (a.regs.get .rsp) 2904)
    (fits : l.fits) (e : Entered fast base .point s t)
    (can : canonical (base + 89#64) = true) : ReturnSlot l.child t := by
  let sp := a.regs.get .rsp
  have cap : 2904 ≤ sp.toNat := room.available
  have pos : callerLink t = stackRegion (savedAt sp 88) 8 := by
    rw [callerLink,h.stack,stackRegion,savedAt,savedAt,BitVec.sub_sub]
    rfl
  have cover (p : Val) (hit : (callerLink t).Contains p) : (stackRegion sp 96).Contains p := by
    change (t.regs.get .rsp).toNat ≤ p.toNat ∧ p.toNat < (t.regs.get .rsp).toNat + 8 at hit
    rw [h.stack] at hit
    change (savedAt sp 96).toNat ≤ p.toNat ∧ p.toNat < (savedAt sp 96).toNat + 96
    exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 8 ≤ 96) _)⟩
  have work : l.work.Disjoint (callerLink t) := fun p u =>
    room.scratch p ⟨room.sub (by decide : 96 ≤ 2904) (cover p u.2),room.valid.inside p u.1⟩
  refine ⟨?_,fun p hit => work p ⟨room.valid.workspace_inside fits p hit.1,hit.2⟩,fun p hit => work p ⟨room.valid.temp_inside fits p hit.1,hit.2⟩,?_,?_⟩
  · rw [pos]
    apply stackRegion_valid
    have limit := frame_base_end sp 88 (by omega)
    unfold savedAt
    omega
  · rw [h.stack]
    exact fun p hit => room.slots (by decide : 96 + 2808 ≤ 2904) p ⟨cover p hit.2,hit.1⟩
  · rw [e.link]
    exact can

#print axioms Worker.link

end Crypto.BlsSign.X86_64.Stages
