import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftTransfer

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

attribute [local irreducible] args located

def advance (s : State) := runDecoded (code .back) s
def backLog (s : State) := decodedEvents (code .back) s

structure Back (c : Context) (l : Layout) (v : Input) (p : Prefix)
    (y : Values) (u : State) (i : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 1088#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  data : Shifts.Progress l v y (i+1) s.mem
  pointer : s.readReg64 .x21 = Shifts.indices l v
  idx : (s.readReg64 .x27).toNat = i
  live : s.status = .Running

theorem Back.effect (h : Back c l v p y u i s) :
    (advance s).pc = c.base + 1040#64 ∧ Arrays.Keep s (advance s) ∧
    (advance s).mem = s.mem ∧
    (advance s).readReg64 .x27 = s.readReg64 .x27 + 1 := by
  simp only [advance,Control.advance,h.pc,BitVec.add_assoc]
  simp (config := {decide := true}) [Arrays.Keep,State.setPC,State.writeReg64,State.readReg64,RegFile.write,RegFile.read]

theorem Back.path (h : Back c l v p y u i s) : Path c s (backLog s) (advance s) :=
  replay (c := c) .back s h.pc h.image (h.effect.2.1.2.2.2.2.2.2.2.2.2.trans h.live)

theorem Back.pair (h : Back c l v p y u i s) (g : Back c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (advance s) ∧ Path c t log (advance t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans ((congrArg Stack.body same).trans g.bank.sp.symm)
  have idx := BitVec.eq_of_toNat_eq (h.idx.trans g.idx.symm)
  have count := BitVec.eq_of_toNat_eq (h.bank.count.trans g.bank.count.symm)
  have eq : backLog s = backLog t := (Control.same_trace s t pc sp idx count).2
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Back.nextIndex (h : Back c l v p y u i s) : ((advance s).readReg64 .x27).toNat = i+1 := by
  have bound := h.data.bound
  have count := h.bank.count
  rw [h.effect.2.2.2,BitVec.toNat_add,h.idx]
  change (i + 1) % 2^64 = i+1
  omega

theorem Back.next (h : Back c l v p y u i s) :
    Cursor c l v p y u (i+1) (advance s) := by
  obtain ⟨pc,keep,mem,_⟩ := h.effect
  refine ⟨pc,Blocks.sameImage h.image mem,?_,?_,keep.2.2.2.1.trans h.pointer,h.nextIndex,keep.2.2.2.2.2.2.2.2.2.trans h.live⟩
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
