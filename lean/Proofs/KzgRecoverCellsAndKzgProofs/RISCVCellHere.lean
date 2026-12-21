import Proofs.KzgRecoverCellsAndKzgProofs.RISCVParseState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.RISCV64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : CPU}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List (List Crypto.RISCV64.Access)}


structure Here (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (s : CPU) : Prop where
  row : Row l v u ys.length s
  pc : s.pc = c.base + 144#64
  data : Checked l v ys s.mem
  image : Installed c s
  grants : Grants c .test s

theorem Here.guard (h : Here c l v u ys s) :
    Row l v u ys.length (tested s) ∧ Checked l v ys (tested s).mem ∧
    (tested s).pc = c.base + (if ys.length < v.cells.size then 148#64 else 180#64) := by
  obtain ⟨r,m,rest⟩ := h.row.test h.data.rows.size h.pc
  exact ⟨r,by rw [m]; exact h.data,rest⟩

theorem Here.path (h : Here c l v u ys s) : Path c s (observations (code .test) s) (tested s) :=
  replay .test s h.pc h.image h.grants

theorem Here.paired (h : Here c l v u ys s) (g : Here c l v w ys t) :
    ∃ xs, Path c s xs (tested s) ∧ Path c t xs (tested t) ∧ xs.length = 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq := (same_trace s t pc).1
  have right := g.path
  rw [← eq] at right
  exact ⟨_,h.path,right,rfl⟩

structure Invoke (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (s : CPU) : Prop where
  here : Here c l v u ys s
  lt : ys.length < v.cells.size
  args : Grants c .args (tested s)
  site : CellVerifierSite (target c.base) (child c (tested s))

theorem Invoke.start (h : Invoke c l v u ys s) : Start c l v u (tested s) ys.length := by
  have a := h.here.guard.1
  have pos := h.here.guard.2.2
  rw [if_pos h.lt] at pos
  exact ⟨⟨pos,Blocks.keep h.here.path h.here.image,h.args⟩,
    a.bindings,a.table.room.space,a.current⟩

theorem Invoke.valid (h : Invoke c l v u ys s) : (make l v ys.length).Valid :=
  CellRow.make_valid h.start.space.valid h.here.row.table.room.ready h.lt

#print axioms Here.guard
#print axioms Here.path
#print axioms Here.paired
#print axioms Invoke.start
#print axioms Invoke.valid
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
