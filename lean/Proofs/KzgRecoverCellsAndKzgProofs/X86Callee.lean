import Proofs.KzgRecoverCellsAndKzgProofs.X86SiteAfter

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

open Crypto.Kzg.Fk20.X86_64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.X86_64 (byteView)
open Crypto.Baseline (KeepsBorrowed)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : Cpu}

attribute [local irreducible] launch

inductive Callee (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | decoder {i x e y} (run : Decoder ctx env i x e y) :
      Callee ctx env i x e y
  | root {i x e y} (run : Expanding ctx env i x e y) :
      Callee ctx env i x e y
  | transfer {i x e y} (run : Transfer ctx env i x e y) :
      Callee ctx env i x e y
  | index {i x e y} (run : Index ctx env i x e y) :
      Callee ctx env i x e y
  | mul {i x e y} (run : Multiplying ctx env i x e y) :
      Callee ctx env i x e y
  | field {i x e y} (run : Field ctx env i x e y) :
      Callee ctx env i x e y
  | vector {i x e y} (run : Simd ctx env i x e y) :
      Callee ctx env i x e y
  | transform {i x e y} (run : FftCall ctx env i x e y) :
      Callee ctx env i x e y
  | inverse {i x e y} (run : BatchInverseCall ctx env i x e y) :
      Callee ctx env i x e y
  | turns (b : Transforms.Step) {i x e y} (run : Twisting ctx b env i x e y) :
      Callee ctx env i x e y

structure Bindings (ctx : Context) (l : Layout) (v : Input) (u : Cpu) : Prop where
  rights : Rights ctx u
  pc : u.rip = ctx.place.base
  text : Text ctx
  initial : ∀ {s hist ys}, Duplicate.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Plain .forward ctx.place s, FftRights (ctx := ctx) j
  back : ∀ {s hist ys}, PointLoop.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Plain .numerator ctx.place s, FftRights (ctx := ctx) j
  divisor : ∀ {s hist ys}, CosetPhase.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Inverting.Invoke ctx.place s, BatchInverseRights (ctx := ctx) j
  shift : ∀ {s hist ys}, Numerator.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .shift ctx.place s, ChildArea (ctx := ctx) j
  denominator : ∀ {s hist ys}, SecondCopy.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .denominator ctx.place s, ChildArea (ctx := ctx) j
  restore : ∀ {s hist ys}, Division.Reach ctx.place l v u hist (some ys) s →
    ∀ j : Spectral.Twisted .restore ctx.place s, ChildArea (ctx := ctx) j

theorem Bindings.access (h : Bindings ctx l v u) : PipelineAccess ctx (Callee ctx) l v u where
  rights := h.rights
  decoder := fun _ {_ _ _ _} path => .decoder path
  root := fun _ {_ _ _ _} path => .root path
  pc := h.pc
  text := h.text
  transfer := fun _ {_ _ _ _} path => .transfer path
  index := fun _ {_ _ _ _} path => .index path
  mul := fun _ {_ _ _ _} path => .mul path
  field := fun _ {_ _ _ _} path => .field path
  vector := fun _ {_ _ _ _} path => .vector path
  transform := fun _ {_ _ _ _} path => .transform path
  inverse := fun _ {_ _ _ _} path => .inverse path
  initial := h.initial
  back := h.back
  divisor := h.divisor
  turns := fun b _ {_ _ _ _} path => .turns b path
  shift := h.shift
  denominator := h.denominator
  restore := h.restore

#print axioms Bindings.access
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
