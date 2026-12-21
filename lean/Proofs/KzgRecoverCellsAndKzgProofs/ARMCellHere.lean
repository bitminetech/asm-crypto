import Proofs.KzgRecoverCellsAndKzgProofs.ARMParseState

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


structure Here (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (s : State) : Prop where
  row : Row l v u ys.length s
  pc : s.pc = c.base + 184#64
  data : Checked l v ys s.mem
  image : Installed c s
  grants : Grants c .test s

theorem Here.guard (h : Here c l v u ys s) :
    Row l v u ys.length (tested s) ∧ Checked l v ys (tested s).mem ∧
    (tested s).pc = c.base + (if ys.length < v.cells.size then 192#64 else 220#64) := by
  obtain ⟨r,m,rest⟩ := h.row.test h.data.rows.size h.pc
  exact ⟨r,by rw [m]; exact h.data,rest⟩

theorem Here.path (h : Here c l v u ys s) : Path c s (decodedEvents (code .test) s) (tested s) :=
  replay .test s h.pc h.image h.grants

theorem Here.paired (h : Here c l v u ys s) (g : Here c l v w ys t)
    (same : stack u = stack w) :
    ∃ xs, Path c s xs (tested s) ∧ Path c t xs (tested t) ∧ xs.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have sp : s.sp = t.sp := by rw [h.row.bindings.sp,g.row.bindings.sp,same]
  have eq := (same_trace s t pc sp (h.row.current.trans g.row.current.symm)
    (BitVec.toNat_inj.mp (h.row.size.trans g.row.size.symm))).1
  have right := g.path
  rw [← eq] at right
  exact ⟨_,h.path,right,rfl⟩

structure Invoke (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (s : State) : Prop where
  here : Here c l v u ys s
  lt : ys.length < v.cells.size
  site : CellVerifierSite (target c.base) (child c (tested s))

theorem Invoke.start (h : Invoke c l v u ys s) : Start c l v u (tested s) ys.length := by
  have a := h.here.guard.1
  have pos := h.here.guard.2.2
  rw [if_pos h.lt] at pos
  exact ⟨⟨pos,Blocks.keep h.here.path h.here.image,a.live⟩,
    a.bindings,a.table.room.space,a.current⟩

theorem Invoke.valid (h : Invoke c l v u ys s) : (make l v ys.length).Valid :=
  CellRow.make_valid h.start.space.valid h.here.row.table.room.ready h.lt

#print axioms Here.guard
#print axioms Here.path
#print axioms Here.paired
#print axioms Invoke.start
#print axioms Invoke.valid
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
