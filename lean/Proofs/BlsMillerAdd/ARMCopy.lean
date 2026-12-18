import Proofs.BlsMillerAdd.ARMLoop
import Proofs.BlsMillerAdd.Transfers
import Proofs.BlsG2Add.ARMFillOne

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5800000

namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsMiller (Layout)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget move)
open Crypto.BlsG2Add.ARM64 (CopyReady)

def afterQ (s : State) := copied (runDecoded copyQ s) 12
def afterT (s : State) := copied (runDecoded copyT s) 18

structure Started (l : Layout) (s t : State) (src dst : Word) (n : Nat) : Prop where
  pointers : Pointers l t
  source : pairSource t = src
  target : pairTarget t = dst
  count : t.readReg64 .x13 = BitVec.ofNat 64 n
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 12#64
  live : t.status = s.status

variable {l : Layout} {s : State}

theorem q_setup (p : Pointers l s) :
    Started l s (runDecoded copyQ s) l.q l.work 12 := by
  have work : s.regs.regs 23#5 = l.work := p.work
  have source : s.regs.regs 21#5 = l.q := p.affine
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨p.point,p.affine,p.scalar,p.line,p.work,p.sp⟩
  all_goals
    simp (config := {decide := true}) [copyQ, move, pairSource, pairTarget, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execMoveWide, State.writeReg, State.writeReg64,
      State.readReg, State.readReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      source, work, BitVec.add_assoc]

theorem t_setup (p : Pointers l s) :
    Started l s (runDecoded copyT s) l.t (l.work + 288#64) 18 := by
  have work : s.regs.regs 23#5 = l.work := p.work
  have source : s.regs.regs 20#5 = l.t := p.point
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨p.point,p.affine,p.scalar,p.line,p.work,p.sp⟩
  all_goals
    simp (config := {decide := true}) [copyT, move, pairSource, pairTarget, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      addImm, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.execMoveWide, State.writeReg, State.writeReg64,
      State.readReg, State.readReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      source, work, BitVec.add_assoc]

theorem copy_done {t : State} {src dst : Word} {n : Nat} (h : Started l s t src dst n)
    (pos : 0 < n) (short : n ≤ 18) (ready : CopyReady s src dst n) :
    (copied t n).mem = copyWords s.mem dst src (2*n) ∧
    Pointers l (copied t n) ∧ (copied t n).pc = s.pc + 28#64 ∧
    (copied t n).status = s.status := by
  have run := copy_prefix t n pos short h.count
    (by rw [h.target]; exact ready.outputValid)
    (by rw [h.source]; exact ready.sourceValid)
    (.inr (by rw [h.target,h.source]; exact ready.separated))
    (by intro i; rw [h.memory,h.source]; exact ready.reads i)
    (by intro i; rw [h.memory,h.target]; exact ready.writes i) n (Nat.le_refl _)
  refine ⟨?_, ⟨run.output.trans h.pointers.point,run.key.trans h.pointers.affine,
    run.count.trans h.pointers.scalar,run.line.trans h.pointers.line,
    run.work.trans h.pointers.work,run.stack.trans h.pointers.sp⟩, ?_,run.live.trans h.live⟩
  · rw [run.memory,h.memory,h.target,h.source]
  · rw [run.pc,if_pos rfl,h.pc,BitVec.add_assoc]
    rfl

theorem q_effect (v : l.Valid) (add : l.addition = true) (p : Pointers l s)
    (reads : ∀ i : Fin 24, s.mem.canRead (l.q + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writes : ∀ i : Fin 24, s.mem.canWrite (l.work + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (afterQ s).mem = copyWords s.mem l.work l.q 24 ∧ Pointers l (afterQ s) ∧
    (afterQ s).pc = s.pc + 28#64 ∧ (afterQ s).status = s.status := by
  obtain ⟨src,dst,sep⟩ := q_regions v add
  exact copy_done (q_setup p) (by decide) (by decide) ⟨src,dst,sep,reads,writes⟩

theorem t_effect (v : l.Valid) (p : Pointers l s)
    (reads : ∀ i : Fin 36, s.mem.canRead (l.t + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writes : ∀ i : Fin 36, s.mem.canWrite (l.work + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (afterT s).mem = copyWords s.mem (l.work + 288#64) l.t 36 ∧ Pointers l (afterT s) ∧
    (afterT s).pc = s.pc + 28#64 ∧ (afterT s).status = s.status := by
  obtain ⟨src,dst,sep⟩ := t_regions v
  exact copy_done (t_setup p) (by decide) (by decide) ⟨src,dst,sep,reads,writes⟩

#print axioms q_setup
#print axioms t_setup
#print axioms copy_done
#print axioms q_effect
#print axioms t_effect

end Crypto.BlsMillerAdd.ARM64
