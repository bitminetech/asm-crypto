import Proofs.KzgComputeCells.X86ExtendRun
import Proofs.KzgFk20.X86ExtendBudget
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.X86_64 (coeff poly output table scope incoming fixedRegions)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.X86_64 (nested nested_holds history_keeps)

structure Ambient (rom : Region → Prop) (w : Session) where
  schedule : Crypto.X86_64.Environment (w.area rom)

def Allowed (rom : Region → Prop) (w : Session) (es : Events) :=
  ∀ e ∈ es, CallAccess (w.area rom) (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2)

structure Extension (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup) (u : Cpu) where
  gate : w.Gate b u
  config : w.ExtendSetup b u
  places : Location rom w u
  input : w.req.Inputs st (view u)
  env : Ambient rom w
  tick : Nat

namespace Extension

variable (a : Extension rom w b st u)

def call : Crypto.Kzg.ExtendedCells.X86_64.Call w.extendProfile w.extendBase := a.gate.call a.config a.input

include a in
theorem route : ComputeCells.Delegated (w.area rom) (scope w.extendProfile w.extendBase u) :=
  a.gate.route a.config a.places

def child : Crypto.Kzg.ExtendedCells.X86_64.Environment a.call.ready :=
  nested a.env.schedule a.tick a.route

structure Ran (es : Events)  (out : Cpu) : Prop where
  path : Crypto.Kzg.ExtendedCells.X86_64.Checked a.call a.child Crypto.Kzg.ExtendedCells.X86_64.stepBound es out
  run : Crypto.Kzg.ExtendedCells.X86_64.Scheduled a.call a.child es out
  result : Crypto.Kzg.ExtendedCells.X86_64.Result w.extendProfile w.extendBase u out
  allowed : Allowed rom w es
  keeps : ∀ p, (w.area rom).protected p → ¬(scope w.extendProfile w.extendBase u).exclusive p →
    (view out).cells p = (view u).cells p

theorem record {out : Cpu}
    (path : Crypto.Kzg.ExtendedCells.X86_64.Checked a.call a.child Crypto.Kzg.ExtendedCells.X86_64.stepBound es out)
    (run : Crypto.Kzg.ExtendedCells.X86_64.Scheduled a.call a.child es out)
    (result : Crypto.Kzg.ExtendedCells.X86_64.Result w.extendProfile w.extendBase u out) : a.Ran es out := by
  refine ⟨path,run,result,?_,?_⟩
  · exact fun e hit => a.route.widen (path.allowed e hit)
  · intro p hit away
    have eq : out.mem.read p = u.mem.read p := by
      apply history_keeps path.path (nested_holds a.env.schedule a.tick a.route hit)
      exact fun e he w => away ((path.allowed e he).2.1 p w)
    simp only [view,byteView,Arm64.Memory.ofFn,eq]

theorem pair (g : Extension rom w b' st' v) :
    ∃ es x y, a.Ran es x ∧ g.Ran es y ∧ es.length ≤ Crypto.Kzg.ExtendedCells.X86_64.stepBound := by
  have shared : Crypto.Kzg.ExtendedCells.X86_64.PublicCall a.call g.call :=
    ⟨a.gate.stack.trans g.gate.stack.symm,a.gate.input.trans g.gate.input.symm,
      a.gate.extended.trans g.gate.extended.symm,a.gate.table.trans g.gate.table.symm,
      a.gate.output.trans g.gate.output.symm,a.gate.ret.trans g.gate.ret.symm⟩
  obtain ⟨_,_,_,⟨p,left⟩,⟨q,right⟩⟩ := Crypto.Kzg.ExtendedCells.X86_64.fk_entries a.child g.child shared
  obtain ⟨trace,x,y,pa,pb,ra,rb,west,east⟩ := Crypto.Kzg.ExtendedCells.X86_64.complete_pair shared p q left right
  exact ⟨trace,x,y,a.record pa west ra,g.record pb east rb,pa.bound⟩

#print axioms pair
end Extension

end Session

end Crypto.Kzg.Fk20.X86_64
