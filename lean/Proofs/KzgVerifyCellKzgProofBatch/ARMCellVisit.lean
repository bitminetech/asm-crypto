import Proofs.KzgVerifyCellKzgProofBatch.ARMCellHere

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Cells
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.ARM64 (CellVerifierSite SerialResult)
open Crypto.ARM64.Imported (InstructionObservation)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {y : CosetEvals}

structure Visit (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix)
    (ys : List CosetEvals) (s : State) (test args body : List InstructionObservation) (u : State) : Prop where
  invoke : Invoke c l v t p ys s
  length : test.length = 2
  guardPath : Path c s test (tested .cells s)
  count : args.length = (Entrance.Rows.args .cells).length + 1
  prefixRun : Path c (tested .cells s) args (child c (tested .cells s))
  result : SerialResult
    (invoke.start.enter.1.invoke invoke.valid invoke.site) u body

theorem Invoke.paired (h : Invoke c l v t p ys s) (g : Invoke c l v w p ys z)
    (same : stack t = stack w) :
    ∃ test args body u q, Visit c l v t p ys s test args body u ∧ Visit c l v w p ys z test args body q := by
  have sp := congrArg Crypto.BlsMillerLoop.Stack.body same
  obtain ⟨guardLog,left,right,len⟩ := h.here.cursor.paired g.here.cursor
    (h.here.state.bind.sp.trans (sp.trans g.here.state.bind.sp.symm))
  have eq := h.here.test.1.bind.sp.trans (sp.trans g.here.test.1.bind.sp.symm)
  obtain ⟨args,body,u,q,n,one,two,l,r⟩ := h.start.pair g.start h.here.state.table.room.ready h.lt eq
    h.here.test.1.table.data g.here.test.1.table.data h.site g.site
  exact ⟨guardLog,args,body,u,q,⟨h,len,left,n,one,l⟩,⟨g,len,right,n,two,r⟩⟩

variable {test args body : List InstructionObservation}

theorem Visit.bound (h : Visit c l v t p ys s test args body u) :
    body.length ≤ 276 * 64 + 21 := h.result.bounded

theorem Visit.keep (h : Visit c l v t p ys s test args body u) :
    Entrance.Arrays.Keep s u := by
  have i := h.invoke
  have keep := i.start.saved i.here.state.table.room.ready i.lt i.site h.result
  exact i.here.cursor.frame.1.trans keep.1

theorem Visit.state (h : Visit c l v t p ys s test args body u) :
    RowState l v t p ys.length u :=
  h.invoke.start.state h.invoke.here.state.table.room.ready h.invoke.lt h.invoke.site h.result h.invoke.here.test.1

theorem Visit.answer (h : Visit c l v t p ys s test args body u) :
    u.pc = c.base + BitVec.ofNat 64 (offset .cells .resultTest) ∧
    CellRow.Parsed (CellRow.make l v ys.length)
      (v.cells[ys.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.cells.symm))
      u.mem (u.readReg64 .x0) :=
  h.invoke.start.answer h.invoke.here.state.table.room.ready h.invoke.here.test.1.table.data
    h.invoke.lt h.invoke.site h.result

theorem Visit.outcome (h : Visit c l v t p ys s test args body u) :
    (∃ y, u.readReg64 .x0 = 0 ∧
      cellToCosetEvals (v.cells[ys.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.cells.symm)) =
        .ok y ∧ Checked l v p (ys ++ [y]) u.mem) ∨
    (u.readReg64 .x0 = 10 ∧ reference v = (10,none)) := by
  have ok := h.invoke.here.state.table.room.ready
  have checked := h.invoke.here.test.2
  have change := h.invoke.start.impact ok h.invoke.lt h.invoke.site h.result
  rcases h.answer.2.result with ⟨zero,canonical,eq⟩ | ⟨bad,_,err⟩
  · exact .inl ⟨_,zero,eq,checked.success h.invoke.here.test.1.table h.invoke.lt change ⟨canonical,rfl⟩ eq⟩
  · exact .inr ⟨bad,checked.failure ok h.invoke.lt err⟩

#print axioms Invoke.paired
#print axioms Visit.bound
#print axioms Visit.keep
#print axioms Visit.state
#print axioms Visit.answer
#print axioms Visit.outcome
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Cells
