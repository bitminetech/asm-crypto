import Proofs.KzgRecoverCellsAndKzgProofs.ARMRowGate
import Proofs.KzgRecoverCellsAndKzgProofs.CellFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals)
open Entrance.Ascending (Ordered)

def expected (l : Layout) (v : Input) (u : State) : Registers :=
  ⟨(stack u).body,l.settings,BatchImages.IndexCheck.data l.indices (.recover v),
    (l.cells.payload 2048 v.cells.size).base,l.work + 8,l.result,l.proofs⟩

structure Held (l : Layout) (v : Input) (u s : State) : Prop where
  table : Table.State l v (stack u) u.mem s.mem
  regs : bank s = expected l v u
  size : (s.readReg64 .x25).toNat = v.cells.size
  live : s.status = .Running

structure Row (l : Layout) (v : Input) (u : State) (i : Nat) (s : State) : Prop extends Held l v u s where
  current : s.readReg64 .x26 = BitVec.ofNat 64 i

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {i : Nat}

theorem Held.start (e : Entry l v u) (h : Ordered c l v u s) : Held l v u s := by
  have k := h.kept
  refine ⟨Table.State.start ⟨e.space,h.valid⟩ k.contents k.outside,?_,?_,k.live⟩
  · unfold bank expected
    rw [Registers.mk.injEq]
    exact ⟨k.stack,k.settings,k.indices,k.cells,k.work,k.result,k.proofs⟩
  · exact k.n.trans h.valid.lengths.symm

theorem Held.bindings (h : Held l v u s) : Parse.Bindings l v u s :=
  ⟨congrArg Registers.top h.regs,congrArg Registers.cells h.regs,congrArg Registers.work h.regs⟩

theorem Held.stackEq (h : Held l v u s) (g : Held l v w t)
    (eq : u.sp = w.sp) : s.sp = t.sp := by
  rw [h.bindings.sp,g.bindings.sp]
  simp only [stack,eq]

theorem Held.same (h : Held l v u s) (b : bank t = bank s) (m : t.mem = s.mem)
    (live : t.status = .Running) (n : t.readReg64 .x25 = s.readReg64 .x25) :
    Held l v u t := by
  refine ⟨?_,b.trans h.regs,?_,live⟩
  · rw [m]; exact h.table
  · rw [n]; exact h.size

#print axioms Held.start
#print axioms Held.bindings
#print axioms Held.stackEq
#print axioms Held.same
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
