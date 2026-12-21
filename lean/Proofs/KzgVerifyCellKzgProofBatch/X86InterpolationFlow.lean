import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationEarly
import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationLate
import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateChild

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
open Crypto.Baseline (BorrowScope Address Authority KeepsBorrowed)
open X86
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native (platform)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : Cpu} {v : Input} {l : Layout}
    {e f d : Log} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.Kzg.Interpolate.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs (stationary serial)
variable {prof : Profile} {b : Val} {a : Authority} {sc : BorrowScope} {tick : Nat}
    {c : Crypto.Kzg.Interpolate.X86_64.Invocation prof b u}

open Crypto.Kzg.Interpolate (promoted_held)
open Entrance

abbrev Interpolating (ctx : Context) :=
  InterpolateCall ctx (Integrate.profile ctx.place) (Integrate.target ctx.place)

theorem interpolationBody {call : FullCall prof b}
    (accept : Contains child (InterpolateCall ctx prof b))
    (g : Rights ctx call.cpu) (h : Within (fullScope prof b call.cpu) ctx.parent)
    (run : Crypto.Kzg.Interpolate.X86_64.Native call (stationary _) e t) :
    Flow ctx child call.cpu e t := by
  obtain ⟨before,inv,scale,finish,rfl,⟨r⟩⟩ := run
  have sub : Within (scope prof b call.cpu) ctx.parent :=
    ⟨fun p hit => h.protect p (promoted_held hit),fun p hit => h.use p (.inl hit)⟩
  have one := interpolationPrefix (call := call.toCall) accept g sub r.early
  have two := one.append (interpolationStep (c := call.ready) accept one.next sub r.first.ran)
  have three := two.append (interpolationInverse (a := r.a) accept two.next h r.inverse)
  have four := three.append (interpolationStep (c := call.ready) accept three.next sub r.second.ran)
  have five := four.append (interpolationShift (a := r.b) accept four.next sub r.shift)
  exact five.append (interpolationStep (c := call.ready) accept five.next sub r.last.ran)

theorem interpolation {r : Integrate.Request ctx.place s} (accept : Contains child (Interpolating ctx))
    (g : Rights ctx (Integrate.entered ctx.place s)) (h : Integrate.Run r e t) :
    Flow ctx child (Integrate.entered ctx.place s) e t := by
  rw [← r.cpu]
  exact interpolationBody (call := r.child) accept ⟨g.perm⟩ ⟨r.protect g.perm,r.writes g.perm⟩ h.native

#print axioms interpolationBody
#print axioms interpolation
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
