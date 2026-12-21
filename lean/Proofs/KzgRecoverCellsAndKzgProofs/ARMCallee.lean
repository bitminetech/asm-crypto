import Proofs.KzgRecoverCellsAndKzgProofs.ARMSiteAfter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {ctx : Context} {child : Extension ctx} {s t u w z : State} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.ARM64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : State}

attribute [local irreducible] launch

inductive Callee (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | decoder {i x e y} (run : Decoder ctx env i x e y) :
      Callee ctx env i x e y
  | root {i x e y} (run : Expanding ctx env i x e y) :
      Callee ctx env i x e y
  | mul {i x e y} (run : Multiplying ctx env i x e y) :
      Callee ctx env i x e y
  | field {i x e y} (run : Field ctx env i x e y) :
      Callee ctx env i x e y
  | transform {i x e y} (run : FftCall ctx env i x e y) :
      Callee ctx env i x e y
  | inverse {i x e y} (run : BatchInverseCall ctx env i x e y) :
      Callee ctx env i x e y
  | turns (b : Transforms.Step) {i x e y} (run : Twisting ctx b env i x e y) :
      Callee ctx env i x e y

structure Bindings (ctx : Context) (_l : Layout) (_v : Input) (u : State) : Prop where
  rights : Rights ctx u
  pc : u.pc = ctx.place.base

theorem Bindings.access (h : Bindings ctx l v u) : PipelineAccess ctx (Callee ctx) l v u where
  rights := h.rights
  decoder := fun _ {_ _ _ _} path => .decoder path
  root := fun _ {_ _ _ _} path => .root path
  pc := h.pc
  mul := fun _ {_ _ _ _} path => .mul path
  field := fun _ {_ _ _ _} path => .field path
  transform := fun _ {_ _ _ _} path => .transform path
  inverse := fun _ {_ _ _ _} path => .inverse path
  turns := fun b _ {_ _ _ _} path => .turns b path

#print axioms Bindings.access
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
