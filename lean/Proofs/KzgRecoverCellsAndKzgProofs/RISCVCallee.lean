import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSiteAfter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
variable {ctx : Context} {child : Extension ctx} {s t u w z : CPU} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.RISCV64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : CPU}

attribute [local irreducible] launch

inductive Callee (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | decoder {i m x e n y} (run : Decoder ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | root {i m x e n y} (run : Generating ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | mul {i m x e n y} (run : Multiplying ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | transform {i m x e n y} (run : FftCall ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | inverse {i m x e n y} (run : BatchInverseCall ctx env i m x e n y) :
      Callee ctx env i m x e n y
  | turns {i m x e n y} (run : Twisting ctx env i m x e n y) :
      Callee ctx env i m x e n y

structure Bindings (ctx : Context) (l : Layout) (v : Input) (u : CPU) : Prop where
  rights : Rights ctx u
  image : IndexImage v u
  windows : RootWindows ctx
  reversal : ReversalCode ctx
  text : ProtectedText ctx
  shift : ∀ {s hist ys}, Numerator.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .shift ctx.place s, Includes (ctx := ctx) j
  denominator : ∀ {s hist ys}, SecondCopy.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .denominator ctx.place s, Includes (ctx := ctx) j
  restore : ∀ {s hist ys}, Division.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .restore ctx.place s, Includes (ctx := ctx) j

theorem Bindings.access (h : Bindings ctx l v u) : PipelineAccess ctx (Callee ctx) l v u where
  rights := h.rights
  decoder := fun _ {_ _ _ _ _ _} path => .decoder path
  root := fun _ {_ _ _ _ _ _} path => .root path
  image := h.image
  windows := h.windows
  reversal := h.reversal
  mul := fun _ {_ _ _ _ _ _} path => .mul path
  transform := fun _ {_ _ _ _ _ _} path => .transform path
  inverse := fun _ {_ _ _ _ _ _} path => .inverse path
  turns := fun _ {_ _ _ _ _ _} path => .turns path
  text := h.text
  shift := h.shift
  denominator := h.denominator
  restore := h.restore

#print axioms Bindings.access
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
