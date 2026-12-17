import Proofs.KzgComputeCells.RISCVExtendRun
import Proofs.KzgFk20.RISCVExtendBudget
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Kzg.ExtendedCells.RISCV64 (coeff poly output table scope fixedRegion constants)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.RISCV64 (nested nested_holds history_keeps history_permissions history_readable)
open Crypto.RISCV64.SailPort

structure Ambient (rom : Region → Prop) (w : Session) where
  schedule : Crypto.RISCV64.MemorySchedule (w.area rom).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ i s, EnvironmentAccess (w.area rom) (event i s)
  ram : ∀ p, (w.area rom).protected p → RAMWindow p 1

def Allowed (rom : Region → Prop) (w : Session) (es : Events) :=
  ∀ e ∈ es, ∀ a ∈ e, CallAccess (w.area rom) (Crypto.RISCV64.memoryEvent a)

structure Extension (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup) (u : CPU) where
  gate : w.Gate b u
  config : w.ExtendSetup b u
  places : Location rom w u
  input : w.req.Inputs st (view u)
  env : Ambient rom w
  tick : Nat
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine u

namespace Extension

variable (a : Extension rom w b st u)

def call : Crypto.Kzg.ExtendedCells.RISCV64.Call w.extendBase := a.gate.call a.config a.input

include a in
theorem route : ComputeCells.Delegated (w.area rom) (scope w.extendBase u) :=
  a.gate.route a.config a.places

def child : Crypto.Kzg.ExtendedCells.RISCV64.Environment w.extendBase u where
  schedule := nested a.env.schedule a.tick a.route
  event i := a.env.event (a.tick + i)
  permitted i t := Crypto.Kzg.ComputeCells.RISCV64.restrict_event a.route (a.env.permitted (a.tick + i) t)
  machine := a.machine
  board := a.board
  initial := a.initial
  parentPlacement := a.config.image.code.parentPlacement
  reversalPlacement := a.config.image.code.reversalPlacement
  rootsPlacement := a.config.image.code.rootsPlacement
  ram p hit := a.env.ram p (a.route.protects p hit)
  encoderPlacement := a.config.image.code.encoderPlacement

structure Ran (es : Events)  (machine : Machine) (out : CPU) : Prop where
  path : Crypto.Kzg.ExtendedCells.RISCV64.Checked a.call a.child Crypto.Kzg.ExtendedCells.RISCV64.stepBound es machine out
  run : Crypto.Kzg.ExtendedCells.RISCV64.SailExecution a.call a.child es out
  result : Crypto.Kzg.ExtendedCells.RISCV64.Result w.extendBase u out
  allowed : Allowed rom w es
  keeps : ∀ p, (w.area rom).protected p → ¬(scope w.extendBase u).exclusive p →
    (view out).cells p = (view u).cells p
  permissions : ∀ p, (w.area rom).protected p → out.mem.perm p = u.mem.perm p
  readable : ∀ p, (w.area rom).protected p → Crypto.Kzg.ComputeCells.RISCV64.Readable out.mem u.mem p

theorem record {out : CPU} {last : Machine}
    (path : Crypto.Kzg.ExtendedCells.RISCV64.Checked a.call a.child Crypto.Kzg.ExtendedCells.RISCV64.stepBound es last out)
    (run : Crypto.Kzg.ExtendedCells.RISCV64.SailExecution a.call a.child es out)
    (result : Crypto.Kzg.ExtendedCells.RISCV64.Result w.extendBase u out) : a.Ran es last out := by
  refine ⟨path,run,result,?_,?_,?_,?_⟩
  · exact fun e hit op present => a.route.widen (path.allowed e hit op present)
  · intro p hit away
    apply history_keeps path.path (nested_holds a.env.schedule a.tick a.route hit)
    exact fun e he op ha w => away ((path.allowed e he op ha).2.1 p w)

  · exact fun _ hit => history_permissions path.path (nested_holds a.env.schedule a.tick a.route hit)
  · exact fun _ hit => history_readable path.path (nested_holds a.env.schedule a.tick a.route hit)

theorem pair (g : Extension rom w b' st' v) :
    ∃ es j k x y, a.Ran es j x ∧ g.Ran es k y ∧ es.length ≤ Crypto.Kzg.ExtendedCells.RISCV64.stepBound := by
  have shared : Crypto.Kzg.ExtendedCells.RISCV64.PublicCall a.call g.call :=
    ⟨a.gate.stack.trans g.gate.stack.symm,a.gate.input.trans g.gate.input.symm,
      a.gate.extended.trans g.gate.extended.symm,a.gate.table.trans g.gate.table.symm,
      a.gate.output.trans g.gate.output.symm,a.gate.ret.trans g.gate.ret.symm⟩
  obtain ⟨_,_,_,_,_,⟨p,left⟩,⟨q,right⟩⟩ := Crypto.Kzg.ExtendedCells.RISCV64.fk_entries a.child g.child shared
  obtain ⟨trace,j,k,x,y,pa,pb,ra,rb,west,east⟩ := Crypto.Kzg.ExtendedCells.RISCV64.complete_pair shared p q left right
  exact ⟨trace,j,k,x,y,a.record pa west ra,g.record pb east rb,pa.bound⟩

#print axioms pair
end Extension

end Session

end Crypto.Kzg.Fk20.RISCV64
