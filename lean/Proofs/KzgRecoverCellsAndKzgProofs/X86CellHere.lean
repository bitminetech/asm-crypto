import Proofs.KzgRecoverCellsAndKzgProofs.X86ParseState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.X86_64 (CellVerifierSite SerialResult)
open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse (ParserGrant)
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : Cpu}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List Crypto.X86_64.Event}


structure Here (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) : Prop where
  row : Row l v u ys.length s
  pc : s.rip = c.base + 182#64
  data : Checked l v ys (byteView s.mem)
  image : Installed c s
  grants : Grants c .test s
  target : canonical (c.base + 234#64) = true

theorem Here.guard (h : Here c l v u ys s) :
    Row l v u ys.length (tested s) ∧ Checked l v ys (byteView (tested s).mem) ∧
    (tested s).regs.get .rax = BitVec.ofNat 64 ys.length ∧
    (tested s).rip = c.base + (if ys.length < v.cells.size then 193#64 else 234#64) := by
  obtain ⟨r,m,rest⟩ := h.row.test h.data.rows.size h.pc h.target
  exact ⟨r,by rw [m]; exact h.data,rest⟩

theorem Here.path (h : Here c l v u ys s) : Path c s (rangeEvents (code .test) s) (tested s) :=
  replay .test s h.pc h.image h.grants

theorem Here.paired (h : Here c l v u ys s) (g : Here c l v w ys t)
    (same : stack u = stack w) :
    ∃ xs, Path c s xs (tested s) ∧ Path c t xs (tested t) ∧ xs.length = 3 := by
  have pc := h.pc.trans g.pc.symm
  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [h.row.bindings.sp,g.row.bindings.sp,same]
  have eq := (same_trace s t h.row.live g.row.live pc sp).1
  have right := g.path
  rw [← eq] at right
  exact ⟨_,h.path,right,rfl⟩

structure Invoke (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) : Prop where
  here : Here c l v u ys s
  lt : ys.length < v.cells.size
  args : Grants c .args (tested s)
  targetOK : canonical (BatchImages.CellRoutine.target call c.base) = true
  push : Crypto.HMACSHA256.X86_64.PermittedAccesses c.auth (prepared (tested s))
    (BatchImages.CellRoutine.X86_64.Calls.call call)
    (BatchImages.CellRoutine.X86_64.Calls.callPush (prepared (tested s)))
  site : ParserGrant (target c.base) (child c (tested s)) c.auth

theorem Invoke.start (h : Invoke c l v u ys s) : Start c l v u (tested s) ys.length := by
  have a := h.here.guard.1
  have pos := h.here.guard.2.2.2
  rw [if_pos h.lt] at pos
  exact ⟨⟨pos,Blocks.keep h.here.path h.here.image,a.live,h.args,h.targetOK,h.push⟩,
    a.bindings,a.table.room.space,h.here.guard.2.2.1⟩

theorem Invoke.valid (h : Invoke c l v u ys s) : (make l v ys.length).Valid :=
  CellRow.make_valid h.start.space.valid h.here.row.table.room.ready h.lt

#print axioms Here.guard
#print axioms Here.path
#print axioms Here.paired
#print axioms Invoke.start
#print axioms Invoke.valid
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
