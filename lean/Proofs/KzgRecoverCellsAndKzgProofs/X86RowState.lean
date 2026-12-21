import Proofs.KzgRecoverCellsAndKzgProofs.X86RowGate
import Proofs.KzgRecoverCellsAndKzgProofs.CellFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals)
open Entrance.Ascending (Ordered)
open Crypto.X86_64 (byteView)

def expected (l : Layout) (v : Input) (u : Cpu) : Registers :=
  ⟨(stack u).body,l.settings,BatchImages.IndexCheck.data l.indices (.recover v),
    (l.cells.payload 2048 v.cells.size).base,l.work + 8,l.result,l.proofs⟩

structure Held (l : Layout) (v : Input) (u s : Cpu) : Prop where
  table : Table.State l v (stack u) (byteView u.mem) (byteView s.mem)
  regs : bank s = expected l v u
  size : (count s).toNat = v.cells.size
  live : s.ms = none

structure Row (l : Layout) (v : Input) (u : Cpu) (i : Nat) (s : Cpu) : Prop extends Held l v u s where
  current : index s = BitVec.ofNat 64 i

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {i : Nat}

theorem Held.start (e : Entry l v u) (h : Ordered c l v u s) : Held l v u s := by
  have k := h.kept
  refine ⟨Table.State.start ⟨e.space,h.valid⟩ k.contents k.outside,?_,?_,k.live⟩
  · unfold bank expected
    rw [Registers.mk.injEq]
    exact ⟨k.stack,k.settings,k.indices,k.cells,k.work,k.result,k.proofs⟩
  · rw [count,k.stack]
    simp
    exact k.n.trans h.valid.lengths.symm

theorem Held.bindings (h : Held l v u s) : Parse.Bindings l v u s :=
  ⟨congrArg Registers.top h.regs,congrArg Registers.cells h.regs,congrArg Registers.work h.regs⟩

theorem Held.stackEq (h : Held l v u s) (g : Held l v w t)
    (eq : u.regs.get .rsp = w.regs.get .rsp) : s.regs.get .rsp = t.regs.get .rsp := by
  rw [h.bindings.sp,g.bindings.sp]
  simp only [stack,eq]

theorem Held.same (h : Held l v u s) (b : bank t = bank s) (m : t.mem = s.mem)
    (live : t.ms = none) :
    Held l v u t := by
  refine ⟨?_,b.trans h.regs,?_,live⟩
  · rw [m]; exact h.table
  · have sp : t.regs.get .rsp = s.regs.get .rsp := congrArg Registers.top b
    rw [count,sp,m]; exact h.size

#print axioms Held.start
#print axioms Held.bindings
#print axioms Held.stackEq
#print axioms Held.same
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
