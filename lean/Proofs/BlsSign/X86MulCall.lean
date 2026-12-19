import Proofs.BlsSign.X86MulResult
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


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
variable {ra rb : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

structure MulSupply (l : Layout) (base : Address) (auth : Authority) (a : Cpu) : Prop where
  target : canonical (mulBase hasADX base) = true
  push : Push auth a
  install : ∀ s, View l a s → MulArgs l base hasADX a s →
    BlsG2Mul.Canonical (byteView s.mem) l.temp → ∃ c : BlsG2Mul.Standard.X86_64.Resources (mulBase hasADX base),
      c.cpu = s ∧ c.authority = auth

theorem Advance.call_pair (p : Entry l msg dst base hasADX ra a) (q : Entry l msg dst base hasADX rb b)
    (x : Advance l base a s) (y : Advance l base b t)
    (left : MulSupply l base ra a) (right : MulSupply l base rb b) (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e ≤ 7 ∧ LinkedReplay (profileWrapperFamily hasADX base) ra s e (entered hasADX .mul s) ∧
      LinkedReplay (profileWrapperFamily hasADX base) rb t e (entered hasADX .mul t) := by
  have same : s.regs.get .rsp = t.regs.get .rsp :=
    x.exit.stack.trans ((congrArg (· - 88#64) stack).trans y.exit.stack.symm)
  obtain ⟨e,i,j,n⟩ := invoke_paired .mul x.pc y.pc x.exit.live y.exit.live same
    (p.image _ x.view) (q.image _ y.view) p.code q.code
    ((left.push.at_stack x.exit.stack).invoke _ x.pc x.exit.live p.code)
    ((right.push.at_stack y.exit.stack).invoke _ y.pc y.exit.live q.code)
  exact ⟨e,by omega,i,j⟩

theorem Advance.installed (p : Entry l msg dst base hasADX ra a) (x : Advance l base a s)
    (fits : l.fits) (left : MulSupply l base ra a) :
    ∃ c : BlsG2Mul.Standard.X86_64.Resources (mulBase hasADX base),
      c.cpu = entered hasADX .mul s ∧ c.authority = ra ∧ MulArgs l base hasADX a c.cpu ∧
      ∀ t, MulEffect c.cpu t → Multiplied l base a t := by
  have e := entered_effect .mul x.pc x.exit.live left.target
  have r := (x.ready p.inputs.room fits e).1
  obtain ⟨c,eq,authEq⟩ := left.install _ r.view r.args r.factors.canonical
  refine ⟨c,eq,authEq,by rw [eq];exact r.args,?_⟩
  intro t h
  rw [eq] at h
  exact x.product p fits e h

#print axioms Advance.call_pair
#print axioms Advance.installed

end Crypto.BlsSign.X86_64.Stages
