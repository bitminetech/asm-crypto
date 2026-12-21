import Proofs.KzgVerifyCellKzgProofBatch.RISCVShiftTransfer

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

attribute [local irreducible] args located

open Crypto.Poly1305.RISCV64 (execute)

def advance (s : CPU) := execute (code .back) s
def backLog (s : CPU) := observations (code .back) s

structure Back (c : Context) (l : Layout) (v : Input) (p : Prefix)
    (y : Values) (u : CPU) (i : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + 844#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  data : Shifts.Progress l v y (i+1) s.mem
  pointer : s.reg 19 = Shifts.indices l v
  idx : (s.reg 25).toNat = i

theorem Back.effect (h : Back c l v p y u i s) :
    (advance s).pc = c.base + 796#64 ∧ Arrays.Keep s (advance s) ∧
    (advance s).mem = s.mem ∧
    (advance s).reg 25 = s.reg 25 + 1 := by
  simp only [advance,Control.advance,h.pc,BitVec.add_assoc]
  simp (config := {decide := true}) [Arrays.Keep,CPU.reg,CPU.put]

theorem Back.path (h : Back c l v p y u i s) : Path c s (backLog s) (advance s) :=
  replay (c := c) .back s h.pc h.image ⟨rfl,rfl,trivial⟩

theorem Back.pair (h : Back c l v p y u i s) (g : Back c l v p y w i t)
    (_same : stack u = stack w) :
    ∃ log, Path c s log (advance s) ∧ Path c t log (advance t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have eq : backLog s = backLog t := (Control.same_trace s t pc).2
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Back.nextIndex (h : Back c l v p y u i s) : ((advance s).reg 25).toNat = i+1 := by
  have bound := h.data.bound
  have count := h.bank.count
  rw [h.effect.2.2.2,BitVec.toNat_add,h.idx]
  change (i + 1) % 2^64 = i+1
  omega

theorem Back.next (h : Back c l v p y u i s) :
    Cursor c l v p y u (i+1) (advance s) := by
  obtain ⟨pc,keep,mem,_⟩ := h.effect
  refine ⟨pc,Blocks.sameImage h.image mem,?_,?_,keep.2.2.2.1.trans h.pointer,h.nextIndex⟩
  · apply h.bank.move keep
    intro off _
    rw [mem]
  · rw [mem]
    exact h.data

#print axioms Back.next
#print axioms Back.effect
#print axioms Back.path
#print axioms Back.pair
#print axioms Back.nextIndex
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift
