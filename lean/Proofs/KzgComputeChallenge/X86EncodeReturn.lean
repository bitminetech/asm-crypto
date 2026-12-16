import Proofs.KzgComputeChallenge.X86Close

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

open Crypto.Kzg.FrToBytes.X86_64 (inputRegion outputRegion)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

variable {load : EncodeLoad c} {env : Environment c} {xs : Trace}


theorem pipeline_eq : reference size (inputBlob s) (commitment s) =
    if size < required then (1,none) else if codeFor s ≠ 0 then (10,none)
    else if pointCode s ≠ 0 then (13,none) else
      (0,some (FrToBytes.referenceBytes (Challenge.referenceBytes (inputBlob s) (commitment s)))) :=
  pipeline _ _ _

variable (a : Encoding c u) (run : EncodeRun load a env tick xs v)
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
  have ok : v.regs.get .rax = 0 := run.result.returnStatus
  refine ⟨?_,fun bad => (bad ok).elim⟩
  rw [pipeline_eq,if_neg (Nat.not_lt.mpr a.call.fit),if_neg (not_not.mpr a.parsed),if_neg (not_not.mpr a.valid),
    answer,ok,if_pos rfl,outputBytes,bytes]

theorem Encoding.resume : Resume s s v := by
  have result := run.result
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack]
    change u.regs.get .rsp + 8#64 = _
    rw [a.args.stack,localStack]
    bv_decide
  exact a.anchor.after ⟨sp,result.live,
    congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) result.platform⟩

#print axioms Encoding.value
end Crypto.Kzg.ComputeChallenge.X86_64
