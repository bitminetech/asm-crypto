import Proofs.KzgRecoverCellsAndKzgProofs.X86CellBegin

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


open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.X86_64 (byteView_write64)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

abbrev Kept (u s t : Cpu) :=
  Unchanged (byteView s.mem) (byteView t.mem) (stackRegion (stack u).sp 48)

theorem Held.preserve (h : Held l v u s) {a : Val}
    (eq : t.mem = s.mem.writeSize .q (addr s) a) : Kept u s t := by
  have fit := h.table.room.space.room
  have part := Entrance.split fit
  have loc := location fit 8#64 (by decide)
  unfold Kept
  rw [eq,byteView_write64,addr,h.bindings.sp]
  have sub := regionSlice_inside _ 8 8 part.localValid (by change 8 + 8 ≤ 40; decide)
  exact fun q hit => Crypto.BlsPairingCheck.outside_store _ _ loc.1 q
    (fun z => part.disjoint q ⟨sub q z,hit⟩)

theorem Held.initKept (h : Held l v u s) : Kept u s (first s) := by
  apply h.preserve (a := 0)
  simp only [first,code,execute,List.foldl_cons,List.foldl_nil,fromReg,store_imm_q _ _ _ _ _ h.live]
  rfl

theorem Held.againKept (h : Held l v u s) (pos : s.rip = c.base + 226#64)
    (target : canonical (c.base + 182#64) = true) : Kept u s (again s) := by
  apply h.preserve (a := index s + 1)
  rw [again,Rows.advance s h.live (by rw [pos,BitVec.add_assoc]; exact target),increased _ h.live]

theorem Here.testKept (h : Here c l v u ys s) : Kept u s (tested s) := by
  have eq := (h.row.test h.data.rows.size h.pc h.target).2.1
  unfold Kept
  rw [eq]
  exact Unchanged.refl _ _

theorem Visit.kept (h : Visit c l v u ys s xs args body z) : Kept u s (gated z) := by
  have room := h.invoke.here.row.table.room
  have impact := h.invoke.start.impact room.ready h.invoke.lt h.invoke.site h.result
  have localEq := impact.localFrame room.space h.invoke.valid
  unfold Kept
  rw [h.row.gate.2]
  exact h.invoke.here.testKept.trans (localEq.sub (Entrance.split room.space.room).savedLocal)

#print axioms Held.preserve
#print axioms Held.initKept
#print axioms Held.againKept
#print axioms Here.testKept
#print axioms Visit.kept
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
