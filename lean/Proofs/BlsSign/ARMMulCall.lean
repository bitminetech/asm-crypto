import Proofs.BlsSign.ARMMulResult
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)

structure MulSupply (l : Layout) (base : Address) (a : State) : Prop where
  install : ∀ s, View l a s → MulArgs l base a s →
    BlsG2Mul.Canonical s.mem l.temp → ∃ c : BlsG2Mul.ARM64.Resources (mulBase base),
      c.cpu = s

theorem Advance.call_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Advance l base fast a s) (y : Advance l base fast b t)
    (_left : MulSupply l base a) (_right : MulSupply l base b) (stack : a.sp = b.sp) :
    ∃ e, List.length e ≤ 7 ∧ LinkedExecution (imageAt base) s e (entered .mul s) ∧
      LinkedExecution (imageAt base) t e (entered .mul t) := by
  have same : s.sp = t.sp :=
    x.exit.stack.trans ((congrArg (· - 128#64) stack).trans y.exit.stack.symm)
  obtain ⟨e,n,i,j⟩ := invoke_paired .mul x.pc y.pc x.exit.live y.exit.live same
    (p.image _ x.view) (q.image _ y.view)
  exact ⟨e,by omega,i,j⟩

theorem Advance.installed (p : Entry l msg dst base a) (x : Advance l base fast a s)
    (fits : l.fits) (left : MulSupply l base a) :
    ∃ c : BlsG2Mul.ARM64.Resources (mulBase base),
      c.cpu = entered .mul s ∧ MulArgs l base a c.cpu ∧
      ∀ t, MulEffect c.cpu t → Multiplied l base fast a t := by
  have e := entered_effect .mul base s x.pc
  have r := (x.ready p.inputs.room fits e).1
  obtain ⟨c,eq⟩ := left.install _ r.view r.args r.factors.canonical
  refine ⟨c,eq,by rw [eq];exact r.args,?_⟩
  intro t h
  rw [eq] at h
  exact x.product p fits e rfl h

#print axioms Advance.call_pair
#print axioms Advance.installed

end Crypto.BlsSign.ARM64.Stages
