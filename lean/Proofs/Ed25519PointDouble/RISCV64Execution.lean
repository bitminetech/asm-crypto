import Proofs.Ed25519PointDouble.RISCV64Sequence

namespace Crypto.Ed25519.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.PointEncode (fields coordinate WellFormed)
open Crypto.Ed25519.PointEncode.ARM64 (readWords_byte)
open Crypto.X25519.Add.RISCV64 (memoryWords)

set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

def stageBudget (n : Nat) : Nat :=
  if bound : n < 14 then
    4 + match (stage ⟨n, bound⟩).operation with
      | .multiply => 236
      | .add => 54
      | .sub => 55
  else 0

def budget : Nat → Nat
  | 0 => 47
  | n + 1 => budget n + stageBudget n

structure Progress {base : Addr} (c : Invocation base) (n : Nat) where
  cpu : CPU
  history : Fin (n + 1) → Values
  start : history 0 = values (capturedCPU c.cpu)
  current : history (Fin.last n) = values cpu
  advances : ∀ k : Fin n, ∀ range : k.val < 14,
    (stage ⟨k.val,range⟩).Relation (history k.castSucc (stage ⟨k.val,range⟩).left)
      (history k.castSucc (stage ⟨k.val,range⟩).right) (history k.succ (stage ⟨k.val,range⟩).dst) ∧
    ∀ slot, slot.Valid → slot ≠ (stage ⟨k.val,range⟩).dst → history k.succ slot = history k.castSucc slot
  index : AtIndex c n cpu
  status : 0 < n → cpu.reg 10#5 = 0
  events : List (List Access)
  execution : BorrowedSailTrace (borrow base c.cpu).protected c.cpu events cpu
  cost : events.length ≤ budget n

theorem progress {base : Addr} (c : Invocation base) (n : Nat) (within : n ≤ 14) :
    Nonempty (Progress c n) := by
  induction n with
  | zero =>
    obtain ⟨events, run, count, _⟩ := captured_counted c
    exact ⟨⟨_, fun _ => values (capturedCPU c.cpu), rfl, rfl, fun k => k.elim0,
      captureBoundary c, fun h => (by omega : False).elim, events, run, count.le⟩⟩
  | succ n ih =>
    obtain ⟨prior⟩ := ih (by omega)
    let i : Cursor := ⟨n, by omega⟩
    obtain ⟨out, step, indexed, events, run, count, _⟩ := nextStage i prior.index
    let h : Fin (n+1+1) → Values := Fin.lastCases (values out) prior.history
    refine ⟨⟨out, h, ?_, Fin.lastCases_last .., ?_, indexed, fun _ => step.status,
      _, prior.execution.append run, ?_⟩⟩
    · rw [show (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc from rfl]
      exact (Fin.lastCases_castSucc ..).trans prior.start
    · intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · intro range
        have next : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
        simp only [h, next, Fin.lastCases_castSucc, Fin.lastCases_last, prior.current]
        exact ⟨step.field, step.keepsValue prior.index.boundary⟩
      · intro range
        have next : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        simpa only [h, next, Fin.lastCases_castSucc] using prior.advances j range
    · rw [List.length_append]
      have limit : stageBudget n = 4 + (match (stage i).operation with | .multiply => 236 | .add => 54 | .sub => 55) :=
        dif_pos i.isLt
      exact Nat.add_le_add prior.cost (limit.symm ▸ count)

theorem coordinateMemory (s : CPU) (p : Addr) (k : Fin 4) :
    coordinate (pointAt s p) k = (memoryWords s (p + BitVec.ofNat 64 (k.val * 32))).bytes := by
  apply Vector.ext
  intro j hj
  simp only [pointAt, coordinate, Vector.getElem_ofFn, BitVec.ofNat_add]
  rw [← BitVec.add_assoc]
  exact (readWords_byte s.mem _ ⟨j, hj⟩).symm

private theorem congrFour {A B : Type} (f : A → A → A → A → B)
    {a b c d e g h i : A} (ha : a = e) (hb : b = g) (hc : c = h) (hd : d = i) :
    f a b c d = f e g h i := by cases ha; cases hb; cases hc; cases hd; rfl

private theorem captureWords {base : Addr} (c : Invocation base) (k : Fin 4) :
    memoryWords (capturedCPU c.cpu) (SlotAddress (capturedCPU c.cpu) (.local (k.val * 32))) =
      memoryWords c.cpu ((inputRegion c.cpu).base + BitVec.ofNat 64 (k.val * 32)) := by
  have word (j : Fin 4) :=
    snapshot_original c (⟨4 * k.val + j.val, by have := k.isLt; have := j.isLt; omega⟩ : Fin 16)
  have offsets (j : Fin 4) : (8 * (4 * k.val + j.val)) = k.val * 32 + 8 * j.val := by omega
  unfold SlotAddress
  rw [(snapshot_regs c).1]
  have chunks (j : Fin 4) := word j
  simp only [offsets, BitVec.ofNat_add, ← BitVec.add_assoc] at chunks
  unfold memoryWords
  have w0 := chunks 0
  have w1 := chunks 1
  have w2 := chunks 2
  have w3 := chunks 3
  simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero] at w0
  exact congrFour Crypto.X25519.Add.Words.mk w0 w1 w2 w3

theorem captureValues {base : Addr} (c : Invocation base) :
    captured (values (capturedCPU c.cpu)) = fields (pointAt c.cpu (inputRegion c.cpu).base) := by
  have coord (k : Fin 4) : values (capturedCPU c.cpu) (.local (k.val * 32)) =
      coordinate (pointAt c.cpu (inputRegion c.cpu).base) k := by
    rw [coordinateMemory]
    exact congrArg Crypto.X25519.Add.Words.bytes (captureWords c k)
  exact congrFour Crypto.Ed25519.PublicKey.PointWords.mk (coord 0) (coord 1) (coord 2) (coord 3)

theorem outputValues (s : CPU) :
    result (values s) = fields (pointAt s (s.reg 8#5)) := by
  have coord (k : Fin 4) : values s (.output (k.val * 32)) = coordinate (pointAt s (s.reg 8#5)) k :=
    (coordinateMemory s _ k).symm
  exact congrFour Crypto.Ed25519.PublicKey.PointWords.mk (coord 0) (coord 1) (coord 2) (coord 3)

end Crypto.Ed25519.PointDouble.RISCV64
