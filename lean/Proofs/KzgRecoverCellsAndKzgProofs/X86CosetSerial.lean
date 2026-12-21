import Proofs.KzgRecoverCellsAndKzgProofs.X86Flow
import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationLate

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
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


variable {ctx : Context} {child : Extension ctx} {s t u w : Cpu} {v : Input} {l : Layout}
    {e f d : Log} {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.Kzg.CosetFft.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs (stationary serial)
variable {prof : Profile} {b : Val} {a : Authority} {sc : BorrowScope} {tick : Nat}
    {c : Crypto.Kzg.CosetFft.X86_64.Invocation prof b u}

open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native (Within shiftSerial fftSerial)
inductive CosetCall (ctx : Context) (prof : Profile) (b : Val) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | wrapper {i x e y a} (run : LinkedSchedule (family prof b) a env i x e y) :
      CosetCall ctx prof b env i x e y
  | fft {i x e y a} (run : Crypto.Kzg.Fft.X86_64.Schedule prof.adx (fftBase b) a env i x e y) :
      CosetCall ctx prof b env i x e y
  | shift {i x e y a} (run : Crypto.Kzg.ShiftVals.X86_64.LinkedSchedule
      (shiftBase b) a env i x e y) : CosetCall ctx prof b env i x e y

theorem cosetWrap (accept : Contains child (CosetCall ctx prof b))
    (g : Rights ctx s) (h : Within (scope prof b u) ctx.parent)
    (run : Wrap (c := c) (stationary _) tick s e t) : Flow ctx child s e t := by
  induction run with
  | one step =>
    have small : ScopedAuthority ctx.parent c.authority :=
      ⟨fun p ok => h.protect p (c.permissions.read p ok),fun p ok => h.use p (c.permissions.write p ok),
       fun p ok => h.protect p (c.permissions.exec p ok)⟩
    exact .linked g (serial step.path) small (fun r j hj => h.protect _ (c.wrapper_held r j hj))
      (fun env {_ _ _} way => accept env (.wrapper way))
  | join _ _ left right =>
    have f := left g
    exact f.append (right f.next)

theorem cosetFft {a : Launch c (stationary _) s tick}
    (accept : Contains child (CosetCall ctx prof b))
    (g : Rights ctx s) (h : Within (scope prof b u) ctx.parent) (run : Crypto.Kzg.Fft.X86_64.Schedule a.fft.ctx.adx a.fft.ctx.base a.fft.ctx.auth (stationary (scope prof b u)) tick s e t) :
    Flow ctx child s e t := by
  have path := fftSerial run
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
  have base : a.fft.ctx.base = fftBase b := a.h.pc
  rw [base] at way
  exact ⟨n,.call (accept env (.fft way)),agree⟩

theorem cosetShift {a : Shifting c (stationary _) s tick}
    (accept : Contains child (CosetCall ctx prof b))
    (g : Rights ctx s) (h : Within (scope prof b u) ctx.parent) (run : Crypto.Kzg.ShiftVals.X86_64.LinkedSchedule (shiftBase b) a.child.borrowed.authority (stationary (scope prof b u)) tick s e t) :
    Flow ctx child s e t := by
  have protect : Crypto.Kzg.ShiftVals.X86_64.Nested.CanRead a.child ctx.parent :=
    fun p hit => h.protect p (a.h.protect c p hit)
  have use : Crypto.Kzg.ShiftVals.X86_64.Nested.CanUse a.child ctx.parent :=
    fun p hit => h.use p (a.h.use c p hit)
  have rights : ScopedAuthority ctx.parent a.child.borrowed.authority :=
    ⟨fun p hit => protect p (a.child.borrowed.permissions.read p hit),
     fun p hit => use p (a.child.borrowed.permissions.write p hit),
     fun p hit => protect p (a.child.borrowed.permissions.exec p hit)⟩
  have path := shiftSerial run
  refine ⟨congrArg (fun p => (p.1,p.2.1,p.2.2.2)) path.keeps_platform,⟨g.perm⟩,
    path.borrowed_accesses rights,?_⟩
  intro env start m same
  obtain ⟨n,way,agree⟩ := path.scheduled env rights
    (fun r j hj => protect _ (Crypto.Kzg.ShiftVals.X86_64.code_held a.child.borrowed r j hj)) start m same
  exact ⟨n,.call (accept env (.shift way)),agree⟩

theorem cosetInner {sh : Bool} (accept : Contains child (CosetCall ctx prof b))
    (g : Rights ctx s) (h : Within (scope prof b u) ctx.parent)
    (run : Crypto.Kzg.CosetFft.X86_64.Native c (stationary _) tick s sh e t) : Flow ctx child s e t := by
  unfold Crypto.Kzg.CosetFft.X86_64.Native at run
  split at run
  · obtain ⟨a,path⟩ := run
    exact cosetShift (a := a) accept g h path
  · obtain ⟨a,path⟩ := run
    exact cosetFft (a := a) accept g h path

theorem cosetBody {a : Call prof b} (accept : Contains child (CosetCall ctx prof b))
    (g : Rights ctx a.cpu) (h : Within (scope prof b a.cpu) ctx.parent)
    (run : Entrance.Cosets.Run a e t) : Flow ctx child a.cpu e t := by
  cases run.native.execution with
  | phases first one mid two last =>
    have f := cosetWrap (c := a.ready) accept g h first
    have w := f.append (cosetInner accept f.next h one)
    have r := w.append (cosetWrap (c := a.ready) accept w.next h mid)
    have z := r.append (cosetInner accept r.next h two)
    exact z.append (cosetWrap (c := a.ready) accept z.next h last)

#print axioms cosetWrap
#print axioms cosetFft
#print axioms cosetShift
#print axioms cosetInner
#print axioms cosetBody
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
