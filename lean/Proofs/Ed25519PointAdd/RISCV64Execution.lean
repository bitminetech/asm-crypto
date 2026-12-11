import Proofs.Ed25519PointAdd.RISCV64Sequence

namespace Crypto.Ed25519.PointAdd.RISCV64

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
  if bound : n < 18 then
    5 + match (stage ⟨n, bound⟩).operation with
      | .multiply => 236
      | .add => 54
      | .sub => 55
  else 0

def budget : Nat → Nat
  | 0 => 79
  | n + 1 => budget n + stageBudget n

structure Progress {base : Addr} (c : Invocation base) (n : Nat) where
  cpu : CPU
  history : Fin (n + 1) → Values
  start : history 0 = values base (capturedCPU c.cpu)
  current : history (Fin.last n) = values base cpu
  advances : ∀ k : Fin n, ∀ range : k.val < 18,
    (stage ⟨k.val,range⟩).Relation (history k.castSucc (stage ⟨k.val,range⟩).left)
      (history k.castSucc (stage ⟨k.val,range⟩).right) (history k.succ (stage ⟨k.val,range⟩).dst) ∧
    ∀ slot, slot.Valid → slot ≠ (stage ⟨k.val,range⟩).dst → history k.succ slot = history k.castSucc slot
  index : AtIndex c n cpu
  status : 0 < n → cpu.reg 10#5 = 0
  events : List (List Access)
  execution : BorrowedSailTrace (borrow base c.cpu).protected c.cpu events cpu
  cost : events.length ≤ budget n

theorem progress {base : Addr} (c : Invocation base) (n : Nat) (within : n ≤ 18) :
    Nonempty (Progress c n) := by
  induction n with
  | zero =>
    obtain ⟨events, run, count, _⟩ := captured_counted c
    exact ⟨⟨_, fun _ => values base (capturedCPU c.cpu), rfl, rfl, fun k => k.elim0,
      captureBoundary c, fun h => (by omega : False).elim, events, run, count.le⟩⟩
  | succ n ih =>
    obtain ⟨prior⟩ := ih (by omega)
    let i : Cursor := ⟨n, by omega⟩
    obtain ⟨out, step, indexed, events, run, count, _⟩ := nextStage i prior.index
    let h : Fin (n+1+1) → Values := Fin.lastCases (values base out) prior.history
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
      have limit : stageBudget n = 5 + (match (stage i).operation with | .multiply => 236 | .add => 54 | .sub => 55) :=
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

private theorem captureWords {base : Addr} (c : Invocation base) (right : Bool) (k : Fin 4) :
    memoryWords (capturedCPU c.cpu)
      (SlotAddress base (capturedCPU c.cpu) (.local (captureOffset right + k.val * 32))) =
      memoryWords c.cpu ((sourceArea c.cpu right).base + BitVec.ofNat 64 (k.val * 32)) := by
  have word (j : Fin 4) :=
    snapshot_original c right (⟨4 * k.val + j.val, by have := k.isLt; have := j.isLt; omega⟩ : Fin 16)
  have offsets (j : Fin 4) : (8 * (4 * k.val + j.val)) = k.val * 32 + 8 * j.val := by omega
  simp only [SlotAddress]
  rw [(snapshot_regs c).1, BitVec.ofNat_add, ← BitVec.add_assoc, ← spillShape]
  have chunks (j : Fin 4) := word j
  simp only [offsets, BitVec.ofNat_add, ← BitVec.add_assoc] at chunks
  unfold memoryWords
  have w0 := chunks 0
  have w1 := chunks 1
  have w2 := chunks 2
  have w3 := chunks 3
  simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero] at w0
  exact congrFour Crypto.X25519.Add.Words.mk w0 w1 w2 w3

theorem captureValues {base : Addr} (c : Invocation base) (right : Bool) :
    captured (values base (capturedCPU c.cpu)) (captureOffset right) =
      fields (pointAt c.cpu (sourceArea c.cpu right).base) := by
  have coord (k : Fin 4) : values base (capturedCPU c.cpu) (.local (captureOffset right + k.val * 32)) =
      coordinate (pointAt c.cpu (sourceArea c.cpu right).base) k := by
    rw [coordinateMemory]
    exact congrArg Crypto.X25519.Add.Words.bytes (captureWords c right k)
  exact congrFour Crypto.Ed25519.PublicKey.PointWords.mk (coord 0) (coord 1) (coord 2) (coord 3)

private theorem coefficientMatches :
    Vector.ofFn (fun k : Fin 32 => coefficientBytes[k.val]!) =
      Crypto.Ed25519.PublicKey.linkedTwiceCoefficient := by decide +kernel

theorem capturedCoefficient {base : Addr} (c : Invocation base) :
    values base (capturedCPU c.cpu) .coefficient = Crypto.Ed25519.PublicKey.linkedTwiceCoefficient := by
  apply Vector.ext
  intro k fit
  let i : Fin 32 := ⟨k, fit⟩
  let p := (coefficientRegion base).base + BitVec.ofNat 64 k
  have held : (coefficientRegion base).Contains p :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ c.coefficientRAM.noWrap k fit
  have inShared : shared base c.cpu p := .inr (.inr (.inr (.inr held)))
  obtain ⟨_, path⟩ := captured_path c
  have byte : (capturedCPU c.cpu).mem.cells p = c.cpu.mem.cells p := by
    apply path.keepsUnwritable
    apply Bool.eq_false_iff.mpr
    intro w
    rcases c.permissions.write p w with stack | output
    · exact c.stackShared _ stack inShared
    · exact c.outputShared _ output inShared
  change (Crypto.X25519.Add.ARM64.readWords (capturedCPU c.cpu).mem (coefficientRegion base).base).bytes[i.val] = _
  rw [readWords_byte _ _ i]
  change UInt8.ofBitVec ((capturedCPU c.cpu).mem.read8 p) = _
  unfold Arm64.Memory.read8
  rw [byte]
  have constant := congrArg (fun v : Vector UInt8 32 => v[k]) coefficientMatches
  exact (c.coefficientLoaded i).trans (by simpa using constant)

theorem outputValues (base : Addr) (s : CPU) :
    result (values base s) = fields (pointAt s (s.reg 8#5)) := by
  have coord (k : Fin 4) : values base s (.output (k.val * 32)) = coordinate (pointAt s (s.reg 8#5)) k :=
    (coordinateMemory s _ k).symm
  exact congrFour Crypto.Ed25519.PublicKey.PointWords.mk (coord 0) (coord 1) (coord 2) (coord 3)

end Crypto.Ed25519.PointAdd.RISCV64
