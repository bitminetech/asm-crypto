import Proofs.KzgComputeCells.ARMExtendRun
import Proofs.KzgFk20.ARMExtendBudget
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.ARM64 (coeff poly output table scope fixedRegions)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.ARM64 (nested nested_holds history_keeps history_permissions history_readable)

structure Ambient (rom : Region → Prop) (w : Session) where
  schedule : BorrowEnvironment (w.area rom) (fun _ => True)
  fpcr : BitVec 32

def Allowed (rom : Region → Prop) (w : Session) (es : Events) :=
  ∀ e ∈ es, CallAccess (w.area rom) (observedAccessEvent e)

structure Extension (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup) (u : State) where
  gate : w.Gate b u
  config : w.ExtendSetup b u
  places : Location rom w u
  input : w.req.Inputs st (view u)
  env : Ambient rom w
  tick : Nat

namespace Extension

variable (a : Extension rom w b st u)

def call : Crypto.Kzg.ExtendedCells.ARM64.Call w.extendBase := a.gate.call a.config a.input

include a in
theorem route : ComputeCells.Delegated (w.area rom) (scope w.extendBase u) :=
  a.gate.route a.config a.places

def child : Crypto.Kzg.ExtendedCells.ARM64.Ambient a.call :=
  ⟨nested a.env.schedule a.tick a.route,a.env.fpcr⟩

structure Ran (es : Events)  (out : State) : Prop where
  path : Crypto.Kzg.ExtendedCells.ARM64.Checked a.call a.child Crypto.Kzg.ExtendedCells.ARM64.stepBound es out
  run : Crypto.Kzg.ExtendedCells.ARM64.Execution a.call a.child es out
  result : Crypto.Kzg.ExtendedCells.ARM64.Result w.extendBase u out
  allowed : Allowed rom w es
  keeps : ∀ p, (w.area rom).protected p → ¬(scope w.extendBase u).exclusive p →
    (view out).cells p = (view u).cells p
  permissions : ∀ p, (w.area rom).protected p → out.mem.perm p = u.mem.perm p
  readable : ∀ p, (w.area rom).protected p → Crypto.Kzg.ComputeCells.ARM64.Readable out.mem u.mem p

theorem record {out : State}
    (path : Crypto.Kzg.ExtendedCells.ARM64.Checked a.call a.child Crypto.Kzg.ExtendedCells.ARM64.stepBound es out)
    (run : Crypto.Kzg.ExtendedCells.ARM64.Execution a.call a.child es out)
    (result : Crypto.Kzg.ExtendedCells.ARM64.Result w.extendBase u out) : a.Ran es out := by
  refine ⟨path,run,result,?_,?_,?_,?_⟩
  · exact fun e hit => a.route.widen (path.allowed e hit)
  · intro p hit away
    apply history_keeps path.path (nested_holds a.env.schedule a.tick a.route hit)
    exact fun e he w => away ((path.allowed e he).2.1 p w)

  · exact fun _ hit => history_permissions path.path (nested_holds a.env.schedule a.tick a.route hit)
  · exact fun _ hit => history_readable path.path (nested_holds a.env.schedule a.tick a.route hit)

theorem pair (g : Extension rom w b' st' v) :
    ∃ es x y, a.Ran es x ∧ g.Ran es y ∧ es.length ≤ Crypto.Kzg.ExtendedCells.ARM64.stepBound := by
  have shared : Crypto.Kzg.ExtendedCells.ARM64.PublicCall a.call g.call :=
    ⟨a.gate.stack.trans g.gate.stack.symm,a.gate.input.trans g.gate.input.symm,
      a.gate.extended.trans g.gate.extended.symm,a.gate.table.trans g.gate.table.symm,
      a.gate.output.trans g.gate.output.symm,a.gate.ret.trans g.gate.ret.symm⟩
  obtain ⟨_,_,_,⟨p,left⟩,⟨q,right⟩⟩ := Crypto.Kzg.ExtendedCells.ARM64.fk_entries a.child g.child shared
  obtain ⟨trace,x,y,pa,pb,ra,rb,west,east⟩ := Crypto.Kzg.ExtendedCells.ARM64.complete_pair shared p q left right
  exact ⟨trace,x,y,a.record pa west ra,g.record pb east rb,pa.bound⟩

#print axioms pair
end Extension

end Session

end Crypto.Kzg.Fk20.ARM64
