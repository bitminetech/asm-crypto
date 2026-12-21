import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Path Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (Impact area)
open Rows (Held Slots Validated)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Phase}
  {ys : List CosetEvals} {xs log : Log} {j : First p c s} {k : Second c s}

attribute [local irreducible] args launch

structure Parsed (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (s : State) : Prop extends Held l v u s where
  slots : Slots u s
  data : CellRow.Checked l v ys s.mem
  count : ys.length = v.cells.size
  parsed : v.cells.mapM EthLib.Cryptography.Kzg.cellToCosetEvals = .ok ys.toArray

theorem start (h : Validated c l v u ys s) : Parsed l v u ys s :=
  ⟨h.state.toHeld,h.slots,h.data,h.count,h.parsed⟩

theorem Keep.bankEq (h : Keep s t) : bank t = bank s := by
  unfold bank
  rw [Registers.mk.injEq]
  obtain ⟨sp,a,b,d,e,f,g,_⟩ := h
  exact ⟨sp,a,b,d,e,f,g⟩

theorem update {a : Arena.Area} (h : Held l v u s) (eq : bank t = bank s)
    (n : t.readReg64 .x25 = s.readReg64 .x25) (live : t.status = .Running)
    (impact : Impact l v (stack u) a s.mem t.mem) :
    Held l v u t := by
  refine ⟨impact.update h.table,eq.trans h.regs,?_,live⟩
  rw [n]
  exact h.size

theorem Parsed.move {a : Arena.Area} (h : Parsed l v u ys s)
    (next : Held l v u t) (impact : Impact l v (stack u) a s.mem t.mem)
    (ne : a ≠ .evaluations) : Parsed l v u ys t := by
  have room := h.table.room
  have fit := room.space.room
  exact ⟨next,h.slots.keep fit ((impact.locals room).sub (Entrance.split fit).savedLocal),
    impact.rows room ne h.data,h.count,h.parsed⟩

theorem Parsed.advance {a : Arena.Area} (h : Parsed l v u ys s) (same : Keep s t)
    (impact : Impact l v (stack u) a s.mem t.mem)
    (ne : a ≠ .evaluations) : Parsed l v u ys t := by
  have eq := same.bankEq
  obtain ⟨_,_,_,_,_,_,_,n,_,live⟩ := same
  exact h.move (update h.toHeld eq n (live.trans h.live) impact) impact ne

theorem Natural.parsed (h : Natural j xs log t) (b : Parsed l v u ys s) :
    Parsed l v u ys t :=
  b.advance h.back.2 (h.frame b.toHeld) (by cases p <;> decide)

#print axioms start
#print axioms Keep.bankEq
#print axioms update
#print axioms Parsed.move
#print axioms Parsed.advance
#print axioms Natural.parsed
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
