import Proofs.BlsSimpleSwu.ARMGeometry
import Proofs.BlsFp2Inverse.ARMStage
import Proofs.BlsG2Compress.ARMFieldView

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem)

def literalMember (base p : Address) : Prop := ∃ kind, (literalArea base kind).Contains p

structure Context (base : Address) (origin current : State) : Prop where
  loaded : ∀ part, (imageAt base part).CodeLoaded current.mem
  permissions : ∀ p, current.mem.perm p = origin.mem.perm p
  read : ∀ p, origin.mem.canRead p 1 = true → current.mem.canRead p 1 = true
  write : ∀ p, origin.mem.canWrite p 1 = true → current.mem.canWrite p 1 = true
  keepsInput : ∀ p, (input origin).Contains p → current.mem.cells p = origin.mem.cells p
  keepsLiteral : ∀ p, literalMember base p → current.mem.cells p = origin.mem.cells p

theorem initial_context {base : Address} (c : Invocation base) : Context base c.cpu c.cpu :=
  ⟨c.loaded, fun _ => rfl, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Context.advance {base : Address} {origin before after : State} {events : List InstructionObservation}
    (ctx : Context base origin before) (run : LinkedExecution (imageAt base) before events after)
    (keptInput : ∀ p, (input origin).Contains p → after.mem.cells p = before.mem.cells p)
    (keptLiteral : ∀ p, literalMember base p → after.mem.cells p = before.mem.cells p) : Context base origin after :=
  ⟨fun i => run.keeps_code (ctx.loaded i), fun p => (run.keeps_permissions p).trans (ctx.permissions p),
    fun p allowed => Crypto.BlsFp2Inverse.ARM64.keeps_read run p 1 (ctx.read p allowed),
    fun p allowed => Crypto.BlsFp2Inverse.ARM64.keeps_write run p 1 (ctx.write p allowed),
    fun p held => (keptInput p held).trans (ctx.keepsInput p held),
    fun p held => (keptLiteral p held).trans (ctx.keepsLiteral p held)⟩

theorem Context.grants {base : Address} {c : Invocation base} {s : State}
    (ctx : Context base c.cpu s) : ScopedPermissions (scope base c.cpu) s.mem :=
  c.permissions.transport ctx.permissions

structure Cursor (base : Address) (origin current : State) (offset : Nat) : Prop where
  pc : current.pc = base + BitVec.ofNat 64 offset
  stack : current.sp = workingStack origin
  outputPointer : current.readReg64 .x19 = (output origin).base
  inputPointer : current.readReg64 .x20 = (input origin).base
  table : current.readReg64 .x21 = (literalArea base .table).base
  live : current.status = .Running

structure LocalState (base : Address) (origin current : State) (off : Nat) : Prop where
  cursor : Cursor base origin current off
  context : Context base origin current
  saved : ∀ p, (saveArea origin).Contains p → current.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → current.mem.cells p = origin.mem.cells p

#print axioms initial_context
#print axioms Context.advance
#print axioms Context.grants

end Crypto.BlsSimpleSwu.ARM64
