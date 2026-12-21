import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationCalls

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

theorem interpolationInverse {a : Inverting c (stationary _) s tick}
    (accept : Contains child (InterpolateCall ctx prof b))
    (g : Rights ctx s) (h : Within (fullScope prof b u) ctx.parent) (run : a.Run e t) :
    Flow ctx child s e t := by
  have grant : ScopedAuthority (fullScope prof b u) (fullAuthority c) :=
    ⟨fun p x => promoted_held (c.permissions.read p x),
      fun p x => Or.imp (c.permissions.write p) id x,
      fun p x => promoted_held (c.permissions.exec p x)⟩
  have small : ScopedAuthority ctx.parent a.child.child.authority := h.grant grant
  obtain ⟨mid,head,tail⟩ := run.path
  have first := Flow.linked (child := child) g (serial head) small
    (fun _ i fit => small.exec _ (a.child.codeAccess i fit).2)
    (fun env {_ _ _} way => accept env (.header way))
  have path := powSerial tail
  rw [run.traceEq,Crypto.Kzg.BatchInverse.X86_64.Inversion.trace]
  refine first.append ⟨path.keeps_platform,⟨g.perm⟩,path.borrowed_accesses small,?_⟩
  intro env start m same
  obtain ⟨n,way,agree⟩ := path.scheduled env small
    (fun w i fit => small.exec _ (a.child.child.codeAccess w i fit).2)
    (fun i fit => small.exec _ (a.child.child.productAccess i fit).2) start m same
  exact ⟨n,.call (accept env (.power way)),agree⟩

theorem interpolationShift {a : Shifting c (stationary _) s tick}
    (accept : Contains child (InterpolateCall ctx prof b))
    (g : Rights ctx s) (h : Within (scope prof b u) ctx.parent) (run : a.Run e t) :
    Flow ctx child s e t := by
  have protect : Crypto.Kzg.ShiftVals.X86_64.Nested.CanRead a.child ctx.parent :=
    fun p hit => h.protect p (a.h.protect c p hit)
  have use : Crypto.Kzg.ShiftVals.X86_64.Nested.CanUse a.child ctx.parent :=
    fun p hit => h.use p (a.h.use c p hit)
  have rights : ScopedAuthority ctx.parent a.child.borrowed.authority :=
    ⟨fun p hit => protect p (a.child.borrowed.permissions.read p hit),
     fun p hit => use p (a.child.borrowed.permissions.write p hit),
     fun p hit => protect p (a.child.borrowed.permissions.exec p hit)⟩
  have path := shiftSerial run.path
  refine ⟨congrArg (fun p => (p.1,p.2.1,p.2.2.2)) path.keeps_platform,⟨g.perm⟩,
    path.borrowed_accesses rights,?_⟩
  intro env start m same
  obtain ⟨n,way,agree⟩ := path.scheduled env rights
    (fun r j hj => protect _ (Crypto.Kzg.ShiftVals.X86_64.code_held a.child.borrowed r j hj)) start m same
  exact ⟨n,.call (accept env (.shift way)),agree⟩

#print axioms interpolationInverse
#print axioms interpolationShift
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
