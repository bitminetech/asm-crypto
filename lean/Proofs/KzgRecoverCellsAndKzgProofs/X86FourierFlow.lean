import Proofs.KzgRecoverCellsAndKzgProofs.X86PointFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.X86_64 (Event Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {ctx : Context} {child : Extension ctx} {s t u w z : Cpu} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

inductive FftCall (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | run (b : Transforms.Step) {auth} {i x e y} (path : Crypto.Kzg.Fft.X86_64.Schedule ctx.place.adx (Spectral.target ctx.place b) auth env i x e y) :
      FftCall ctx env i x e y

def FftRights {ctx : Context} {s : Cpu} {b} (j : Spectral.Plain b ctx.place s) :=
  ScopedAuthority ctx.parent j.callee.ctx.auth ∧
    Crypto.Kzg.Fft.X86_64.CodeHeld j.callee.ctx.adx j.callee.ctx.base ctx.parent

theorem fft {b} {j : Spectral.Plain b ctx.place s}
    (accept : Contains child (FftCall ctx)) (perm : FftRights (ctx := ctx) j)
    (g : Rights ctx s)
    (h : Spectral.Pass j xs log t) : Serial ctx child s (xs ++ log) t := by
  have first := wrap (child := child) g h.setup
  rw [← j.machine] at first
  have p := h.execution.path
  refine join first ⟨p.keeps_platform,⟨g.perm⟩,p.borrowed_accesses perm.1,?_⟩
  intro env tick m agree
  obtain ⟨n,path,held⟩ := p.scheduled env perm.1 perm.2 tick m agree
  rw [j.feature,j.callee.pc] at path
  exact ⟨n,.call (accept env (.run b path)),held⟩

inductive BatchInverseCall (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | run {auth} {i x e y} (path : Crypto.Kzg.BatchInverse.X86_64.Schedule ctx.place.adx (Inverting.target ctx.place) auth env i x e y) :
      BatchInverseCall ctx env i x e y

def BatchInverseRights {ctx : Context} {s : Cpu} (j : Inverting.Invoke ctx.place s) :=
  ScopedAuthority ctx.parent j.callee.ctx.auth ∧
    Crypto.Kzg.BatchInverse.X86_64.CodeHeld j.callee.ctx.adx j.callee.ctx.base ctx.parent

theorem invert {j : Inverting.Invoke ctx.place s}
    (accept : Contains child (BatchInverseCall ctx)) (perm : BatchInverseRights (ctx := ctx) j)
    (g : Rights ctx s)
    (h : Inverting.Pass j xs log t) : Serial ctx child s (xs ++ log) t := by
  have first := wrap (child := child) g h.setup
  rw [← j.machine] at first
  have p := h.execution.path
  refine join first ⟨p.keeps_platform,⟨g.perm⟩,p.borrowed_accesses perm.1,?_⟩
  intro env tick m agree
  obtain ⟨n,path,held⟩ := p.scheduled env perm.1 perm.2 tick m agree
  rw [j.feature,j.callee.pc] at path
  exact ⟨n,.call (accept env (.run path)),held⟩

#print axioms fft
#print axioms invert
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
