import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationSerial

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

structure Within (inner outer : BorrowScope) : Prop where
  protect : ∀ p, inner.protected p → outer.protected p
  use : ∀ p, inner.exclusive p → outer.exclusive p

theorem Within.grant (h : Within sc ctx.parent) (g : ScopedAuthority sc a) :
    ScopedAuthority ctx.parent a :=
  ⟨fun p ok => h.protect p (g.read p ok),fun p ok => h.use p (g.write p ok),
   fun p ok => h.protect p (g.exec p ok)⟩

inductive InterpolateCall (ctx : Context) (prof : Profile) (b : Val) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | wrapper {i x e y a} (run : LinkedSchedule (family prof b) a env i x e y) :
      InterpolateCall ctx prof b env i x e y
  | roots {i x e y a} (run : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedSchedule
      (rootsBase prof b) a env i x e y) : InterpolateCall ctx prof b env i x e y
  | reverse {i x e y a} (run : Crypto.KzgBitReversal.X86_64.ScheduledExecution
      Crypto.KzgBitReversal.x86Instructions (reversalBase prof b) a env i x e y) :
      InterpolateCall ctx prof b env i x e y
  | fft {i x e y a} (run : Crypto.Kzg.Fft.X86_64.Schedule prof.adx (fftBase prof b) a env i x e y) :
      InterpolateCall ctx prof b env i x e y
  | header {i x e y a} (run : LinkedSchedule
      (Crypto.Kzg.BatchInverse.X86_64.Inversion.header (invertBase prof b)) a env i x e y) :
      InterpolateCall ctx prof b env i x e y
  | power {i x e y a} (run : Crypto.Kzg.FrPow.X86_64.LinkedSchedule
      (Crypto.Kzg.FrPow.X86_64.Inverse.powerBase (invertBase prof b)) a env i x e y) :
      InterpolateCall ctx prof b env i x e y
  | shift {i x e y a} (run : Crypto.Kzg.ShiftVals.X86_64.LinkedSchedule
      (shiftBase prof b) a env i x e y) : InterpolateCall ctx prof b env i x e y

theorem interpolationStep (accept : Contains child (InterpolateCall ctx prof b))
    (g : Rights ctx s) (h : Within (scope prof b u) ctx.parent)
    (path : LinkedSchedule (family prof b) c.authority (stationary (scope prof b u)) tick s e t) :
    Flow ctx child s e t :=
  .linked g (serial path) (h.grant c.permissions)
    (fun r j hj => h.protect _ (c.wrapper_held r j hj))
    (fun env {_ _ _} way => accept env (.wrapper way))

theorem interpolationRoots (accept : Contains child (InterpolateCall ctx prof b))
    (g : Rights ctx s) (h : Within (scope prof b u) ctx.parent)
    (path : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedSchedule (rootsBase prof b)
      c.native_roots.borrowed.authority (stationary (scope prof b u)) tick s e t) :
    Flow ctx child s e t := by
  have small := h.grant c.root_scoped
  have inner := rootSerial path
  refine ⟨inner.keeps_platform,⟨g.perm⟩,inner.borrowed_accesses small,?_⟩
  intro env start m same
  obtain ⟨n,way,agree⟩ := inner.scheduled env small
    (fun r i ok => h.protect _ (c.root_protected _ (.inl (c.native_roots.wrapper_shared r i ok))))
    (fun i ok => h.protect _ (c.root_protected _ (.inl (c.native_roots.multiply_shared i ok))))
    start m same
  exact ⟨n,.call (accept env (.roots way)),agree⟩

#print axioms Within.grant
#print axioms interpolationStep
#print axioms interpolationRoots
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
