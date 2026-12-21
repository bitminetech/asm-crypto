import Proofs.KzgRecoverCellsAndKzgProofs.ARMCellHere

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.ARM64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : State}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List InstructionObservation}


structure Visit (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (s : State) (xs args body : List InstructionObservation) (z : State) : Prop where
  invoke : Invoke c l v u ys s
  length : xs.length = 2
  guardPath : Path c s xs (tested s)
  count : args.length = (code .args).length + 1
  prefixRun : Path c (tested s) args (child c (tested s))
  result : SerialResult (invoke.start.enter.1.invoke invoke.valid invoke.site) z body

theorem Invoke.paired (h : Invoke c l v u ys s) (g : Invoke c l v w ys t)
    (same : stack u = stack w) :
    ∃ xs args body z q, Visit c l v u ys s xs args body z ∧ Visit c l v w ys t xs args body q := by
  obtain ⟨xs,left,right,len⟩ := h.here.paired g.here same
  have sp := h.start.bindings.sp.trans
    ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.start.bindings.sp.symm)
  obtain ⟨args,body,z,q,n,one,two,a,b⟩ := h.start.pair g.start h.here.row.table.room.ready h.lt sp
    h.here.guard.1.table.data g.here.guard.1.table.data h.site g.site
  exact ⟨xs,args,body,z,q,⟨h,len,left,n,one,a⟩,⟨g,len,right,n,two,b⟩⟩

def allowance := 276 * 64 + 21 + 16

theorem Visit.bound (h : Visit c l v u ys s xs args body z) :
    body.length ≤ 276 * 64 + 21 := h.result.bounded

theorem Visit.row (h : Visit c l v u ys s xs args body z) : Row l v u ys.length z :=
  h.invoke.start.row h.invoke.here.guard.1 h.invoke.lt h.invoke.site h.result

theorem Visit.answer (h : Visit c l v u ys s xs args body z) :
    z.pc = c.base + 208#64 ∧
    CellRow.Parsed (make l v ys.length) (v.cells[ys.length]'h.invoke.lt) z.mem (z.readReg64 .x0) :=
  h.invoke.start.answer h.invoke.here.row.table.room.ready h.invoke.here.guard.1.table.data
    h.invoke.lt h.invoke.site h.result

theorem Visit.outcome (h : Visit c l v u ys s xs args body z) :
    (∃ y, z.readReg64 .x0 = 0 ∧ cellToCosetEvals (v.cells[ys.length]'h.invoke.lt) =
        .ok y ∧ Checked l v (ys ++ [y]) z.mem) ∨
    (z.readReg64 .x0 = 10 ∧ reference v = (10,none)) := by
  have room := h.invoke.here.row.table.room
  have checked := h.invoke.here.guard.2.1
  have change := h.invoke.start.impact room.ready h.invoke.lt h.invoke.site h.result
  rcases h.answer.2.result with ⟨zero,canonical,eq⟩ | ⟨bad,_,err⟩
  · exact .inl ⟨_,zero,eq,checked.success room h.invoke.lt change ⟨canonical,rfl⟩ eq⟩
  · exact .inr ⟨bad,CellRow.failure room.ready h.invoke.lt err⟩

#print axioms Invoke.paired
#print axioms Visit.bound
#print axioms Visit.row
#print axioms Visit.answer
#print axioms Visit.outcome
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
