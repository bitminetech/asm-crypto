import Proofs.BlsSign.RISCVMulResult
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)

structure MulSupply (l : Layout) (base : Address) (a : CPU) : Prop where
  install : ∀ s, View l a s → MulArgs l base a s →
    BlsG2Mul.Canonical s.mem l.temp → ∃ c : BlsG2Mul.Standard.RISCV64.Resources (mulBase base),
      c.cpu = s

theorem Advance.call_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Advance l base a s) (y : Advance l base b t)
    (_left : MulSupply l base a) (_right : MulSupply l base b) (_stack : a.reg 2 = b.reg 2) :
    ∃ e, List.length e ≤ 7 ∧ Replay base s e (entered .mul base s) ∧
      Replay base t e (entered .mul base t) := by
  exact invoke_paired .mul s t x.pc y.pc (p.image _ x.view) (q.image _ y.view)
    (p.code _ x.view) (q.code _ y.view)

theorem Advance.installed (p : Entry l msg dst base a) (x : Advance l base a s)
    (fits : l.fits) (left : MulSupply l base a) :
    ∃ c : BlsG2Mul.Standard.RISCV64.Resources (mulBase base),
      c.cpu = entered .mul base s ∧ MulArgs l base a c.cpu ∧
      ∀ t, MulEffect c.cpu t → Multiplied l base a t := by
  have e := entered_effect .mul base s
  have r := (x.ready p.inputs.room fits e).1
  obtain ⟨c,eq⟩ := left.install _ r.view r.args r.factors.canonical
  refine ⟨c,eq,by rw [eq];exact r.args,?_⟩
  intro t h
  rw [eq] at h
  exact x.product p fits e h

#print axioms Advance.call_pair
#print axioms Advance.installed

end Crypto.BlsSign.RISCV64.Stages
