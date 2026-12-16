import Proofs.KzgComputeChallenge.ARMClose

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.Kzg.FrToBytes.ARM64 (inputRegion outputRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

variable {load : EncodeLoad c} {env : Environment rom base s size} {xs : Trace}
  {fpcr : BitVec 32}

theorem pipeline_eq : reference size (inputBlob s) (commitment s) =
    if size < required then (1,none) else if codeFor s ≠ 0 then (10,none)
    else if pointCode s ≠ 0 then (13,none) else
      (0,some (FrToBytes.referenceBytes (Challenge.referenceBytes (inputBlob s) (commitment s)))) :=
  pipeline _ _ _

variable (a : Encoding c u) (run : EncodeRun load a env fpcr tick xs v)
include run

theorem Encoding.intact_after : Intact c v := by
  have route := a.args.delegate a.call load.covered
  constructor
  · intro p hit
    exact (run.kept p (.inl hit) (fun owned =>
      c.mapping.apart p hit (route.exclusive p owned))).trans (a.intact.shared p hit)
  · intro p hit
    have localHit := saves_inside c p hit
    have st := c.local_inside p localHit
    refine (run.kept p (.inr (.inl st)) ?_).trans (a.intact.saved p hit)
    rintro (stack | out)
    · exact a.args.separate a.call.parent p ⟨stack,localHit⟩
    · change (outputRegion u).Contains p at out
      rw [a.args.dest_area] at out
      exact c.mapping.stackOutput p ⟨st,out⟩

theorem Encoding.value : Value c v := by
  have bytes := run.result.bytes
  change toLE 32 (readLimbs v.mem (outputRegion u).base).value =
    FrToBytes.referenceBytes (toLE 32 (readLimbs u.mem (inputRegion u).base).value) at bytes
  rw [a.args.dest_area,a.args.input_area] at bytes
  have digest := a.digest
  unfold Digest at digest
  rw [digest] at bytes
  have ok : v.readReg64 .x0 = 0 := run.result.returnStatus
  refine ⟨?_,fun bad => (bad ok).elim⟩
  rw [pipeline_eq,if_neg (Nat.not_lt.mpr a.call.fit),if_neg (not_not.mpr a.parsed),if_neg (not_not.mpr a.valid),
    answer,ok,if_pos rfl,outputBytes,bytes]

theorem Encoding.resume : Resume s (finalOrigin s u) v := by
  have abi := run.result.abi
  exact ⟨abi.stack.trans a.args.stack,run.result.running,abi.threadPointer.trans a.anchor.thread,
    abi.vectors,abi.fpsr.trans a.anchor.fpsr,(congrFun abi.nonvolatile 0).trans a.anchor.x18⟩

#print axioms Encoding.value
end Crypto.Kzg.ComputeChallenge.ARM64
