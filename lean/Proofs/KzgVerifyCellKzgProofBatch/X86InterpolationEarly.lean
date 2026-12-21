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

open Crypto.BlsXmd.X86_64 (stable_of_platform)

theorem interpolationReverse {ready : ReversalReady prof b u s}
    (accept : Contains child (InterpolateCall ctx prof b))
    (g : Rights ctx s) (h : Within (scope prof b u) ctx.parent)
    (run : ReversalRun c ready (stationary _) tick e t) :
    Flow ctx child s e t := by
  obtain ⟨ops,path⟩ := reverseSerial (sc := Crypto.KzgBitReversal.X86_64.callScope (reversalBase prof b) 6 32 s)
    (tick := 0) run.ran
  have small := h.grant c.permissions
  have access := path.borrowed_accesses small
  refine ⟨stable_of_platform path.keeps_platform,⟨g.perm⟩,access,?_⟩
  intro env start m same
  obtain ⟨n,way,agree⟩ := path.scheduled env access
    (fun i ok => small.exec _ (c.reversalExecute.code i ok).2) start m same
  exact ⟨n,.call (accept env (.reverse way)),agree⟩

theorem interpolationFft {a : Launch c (stationary _) s tick}
    (accept : Contains child (InterpolateCall ctx prof b))
    (g : Rights ctx s) (h : Within (scope prof b u) ctx.parent) (run : a.Run e t) :
    Flow ctx child s e t := by
  have path := fftSerial run.path
  have protect : Crypto.Kzg.Fft.X86_64.Nested.CanRead a.fft ctx.parent :=
    fun p hit => h.protect p (a.h.protected_subset c p hit)
  have use : Crypto.Kzg.Fft.X86_64.Nested.CanUse a.fft ctx.parent :=
    fun p hit => h.use p (a.h.use c p hit)
  have rights : ScopedAuthority ctx.parent a.fft.ctx.auth :=
    ⟨fun p w => protect p (a.fft.rights.read p w),fun p w => use p (a.fft.rights.write p w),
      fun p w => protect p (a.fft.rights.exec p w)⟩
  have scopeCode : Crypto.Kzg.Fft.X86_64.CodeHeld a.fft.ctx.adx a.fft.ctx.base ctx.parent :=
    ⟨fun j h => protect _ (a.fft.ctx.held.main j h),fun j h => protect _ (a.fft.ctx.held.reversal j h),
      fun j h => protect _ (a.fft.ctx.held.mul j h),fun j h => protect _ (a.fft.ctx.held.add j h),
      fun j h => protect _ (a.fft.ctx.held.sub j h)⟩
  refine ⟨path.keeps_platform,⟨g.perm⟩,path.borrowed_accesses rights,?_⟩
  intro env start m same
  obtain ⟨n,way,agree⟩ := path.scheduled env rights scopeCode start m same
  have base : a.fft.ctx.base = fftBase prof b := a.h.pc
  rw [base] at way
  exact ⟨n,.call (accept env (.fft way)),agree⟩

theorem interpolationPrefix {call : Crypto.Kzg.Interpolate.X86_64.Call prof b}
    (accept : Contains child (InterpolateCall ctx prof b))
    (g : Rights ctx call.cpu) (h : Within (scope prof b call.cpu) ctx.parent)
    (run : Crypto.Kzg.Interpolate.X86_64.Scheduled call (stationary _) e t) :
    Flow ctx child call.cpu e t := by
  cases run with
  | phases first root wrap bit third launch path =>
    have one := interpolationStep (c := call.ready) accept g h first.ran
    have two := one.append (interpolationRoots (c := call.ready) accept one.next h root.ran)
    have three := two.append (interpolationStep (c := call.ready) accept two.next h wrap.ran)
    have four := three.append (interpolationReverse accept three.next h bit)
    have five := four.append (interpolationStep (c := call.ready) accept four.next h third.ran)
    exact five.append (interpolationFft (a := launch) accept five.next h path)

#print axioms interpolationReverse
#print axioms interpolationFft
#print axioms interpolationPrefix
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
