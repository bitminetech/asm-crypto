import Proofs.Ed25519PointAdd.X86Sequence
import Proofs.Ed25519PointEncode.ARM64ByteWords

namespace Crypto.Ed25519.PointAdd.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView_read byteView_read64)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PointEncode (fields coordinate)
open Crypto.Ed25519.PointEncode.ARM64 (readWords_byte)
open Crypto.X25519.Add.X86_64 (memoryWords)
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def stageBudget (n : Nat) : Nat :=
  if bound : n < 18 then
    4 + childBound (stage ⟨n, bound⟩).operation
  else 0

def budget : Nat → Nat
  | 0 => 72
  | n + 1 => budget n + stageBudget n

structure Progress {base : Val} (c : Invocation base) (n : Nat) where
  cpu : Cpu
  history : Fin (n + 1) → Values
  start : history 0 = values base (captured c.cpu)
  current : history (Fin.last n) = values base cpu
  advances : ∀ k : Fin n, ∀ range : k.val < 18,
    (stage ⟨k.val,range⟩).Relation (history k.castSucc (stage ⟨k.val,range⟩).left)
      (history k.castSucc (stage ⟨k.val,range⟩).right) (history k.succ (stage ⟨k.val,range⟩).dst) ∧
    ∀ slot, slot.Valid → slot ≠ (stage ⟨k.val,range⟩).dst → history k.succ slot = history k.castSucc slot
  index : AtIndex c (boundaryOffset n) cpu
  saved : ∀ p, (saveArea c.cpu).Contains p → cpu.mem.read p = (saved c.cpu).mem.read p
  status : 0 < n → cpu.regs.get .rax = 0
  rights : ScopedAuthority (borrow base c.cpu) c.auth
  events : List Event
  execution : NativePath base c.auth c.cpu events cpu
  cost : events.length ≤ budget n

theorem progress {base : Val} (c : Invocation base) (n : Nat) (within : n ≤ 18)
    (grants : ScopedAuthority (borrow base c.cpu) c.auth) :
    Nonempty (Progress c n) := by
  induction n with
  | zero =>
    obtain ⟨events, run, count, indexed, _⟩ := capturePath c grants
    exact ⟨⟨_, fun _ => values base (captured c.cpu), rfl, rfl, fun k => k.elim0,
      indexed, snapshotKeepsSave c, fun h => (by omega : False).elim, grants, events, run, count.le⟩⟩
  | succ n ih =>
    obtain ⟨prior⟩ := ih (by omega)
    let i : Cursor := ⟨n, by omega⟩
    obtain ⟨out, step, indexed, events, run, count, _⟩ := nextStage i prior.index grants
    let h : Fin (n+1+1) → Values := Fin.lastCases (values base out) prior.history
    refine ⟨⟨out, h, ?_, Fin.lastCases_last .., ?_, indexed, fun p held => (step.keepsSave prior.index p held).trans (prior.saved p held), fun _ => step.status, grants,
      _, prior.execution.append run, ?_⟩⟩
    · rw [show (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc from rfl]
      exact (Fin.lastCases_castSucc ..).trans prior.start
    · intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · intro range
        have next : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
        simp only [h, next, Fin.lastCases_castSucc, Fin.lastCases_last, prior.current]
        exact ⟨step.field, step.keepsValue prior.index⟩
      · intro range
        have next : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        simpa only [h, next, Fin.lastCases_castSucc] using prior.advances j range
    · rw [List.length_append]
      have limit : stageBudget n = 4 + childBound (stage i).operation :=
        dif_pos i.isLt
      rw [List.length_append, count, budget, limit]
      exact Nat.add_le_add prior.cost (Nat.add_le_add_left step.bound _)

theorem coordinateMemory (s : Cpu) (p : Val) (k : Fin 4) :
    coordinate (pointAt s p) k = (memoryWords s (p + BitVec.ofNat 64 (k.val * 32))).bytes := by
  apply Vector.ext
  intro j hj
  simp only [pointAt, coordinate, Vector.getElem_ofFn, BitVec.ofNat_add]
  rw [← BitVec.add_assoc]
  have same := (readWords_byte (Crypto.X86_64.byteView s.mem) (p + BitVec.ofNat 64 (k.val * 32)) ⟨j, hj⟩).symm
  simpa only [Crypto.X25519.Add.ARM64.readWords, memoryWords, byteView_read64, byteView_read] using same

private theorem congrFour {A B : Type} (f : A → A → A → A → B)
    {a b c d e g h i : A} (ha : a = e) (hb : b = g) (hc : c = h) (hd : d = i) :
    f a b c d = f e g h i := by cases ha; cases hb; cases hc; cases hd; rfl

private theorem captureWords {base : Val} (c : Invocation base) (right : Bool) (k : Fin 4) :
    memoryWords (captured c.cpu) (slotAddress base (captured c.cpu) (.local (copyOffset right + k.val * 32))) =
      memoryWords c.cpu ((readArea c.cpu right).base + BitVec.ofNat 64 (k.val * 32)) := by
  have word (j : Fin 4) :=
    capturedWord c right (⟨4 * k.val + j.val, by have := k.isLt; have := j.isLt; omega⟩ : Fin 16)
  have offsets (j : Fin 4) : (8 * (4 * k.val + j.val)) = k.val * 32 + 8 * j.val := by omega
  unfold slotAddress
  have chunks (j : Fin 4) := word j
  simp only [offsets, BitVec.ofNat_add, ← BitVec.add_assoc] at chunks
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
  unfold memoryWords
  have w0 := chunks 0
  have w1 := chunks 1
  have w2 := chunks 2
  have w3 := chunks 3
  simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero] at w0
  exact congrFour Crypto.X25519.Add.Words.mk w0 w1 w2 w3

theorem captureValues {base : Val} (c : Invocation base) (right : Bool) :
    Crypto.Ed25519.PointAdd.captured (values base (captured c.cpu)) (copyOffset right) =
      fields (pointAt c.cpu (readArea c.cpu right).base) := by
  have coord (k : Fin 4) : values base (captured c.cpu) (.local (copyOffset right + k.val * 32)) =
      coordinate (pointAt c.cpu (readArea c.cpu right).base) k := by
    rw [coordinateMemory]
    exact congrArg Crypto.X25519.Add.Words.bytes (captureWords c right k)
  exact congrFour Crypto.Ed25519.PublicKey.PointWords.mk (coord 0) (coord 1) (coord 2) (coord 3)

private theorem coefficientMatches :
    Vector.ofFn (fun j : Fin 32 => coefficientBytes[j.val]!) =
      Crypto.Ed25519.PublicKey.linkedTwiceCoefficient := by
  decide +kernel

open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem capturedCoefficient {base : Val} (c : Invocation base) :
    values base (captured c.cpu) .coefficient = Crypto.Ed25519.PublicKey.linkedTwiceCoefficient := by
  have w (state : Cpu) : values base state .coefficient =
      coordinate (pointAt state (coefficientRegion base).base) 0 := by
    unfold values
    simpa only [slotAddress, coefficientRegion, Fin.val_zero, Nat.zero_mul, BitVec.add_zero] using
      (coordinateMemory state (coefficientRegion base).base 0).symm
  rw [w]
  apply Vector.ext
  intro k fit
  let p := (coefficientRegion base).base + BitVec.ofNat 64 k
  have inside : (coefficientRegion base).Contains p :=
    caller_region_contains_offset _ c.coefficientFits k fit
  have outside : ¬(stackRegion c.cpu).Contains p :=
    fun h => c.stackShared p h (.inr (.inr (.inr (.inr (.inr inside)))))
  have coordinateZero (state : Cpu) :
      (coordinate (pointAt state (coefficientRegion base).base) 0)[k] =
        UInt8.ofBitVec (state.mem.read p) := by
    simp only [coordinate, pointAt, Vector.getElem_ofFn, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
    rfl
  rw [coordinateZero]
  rw [capturedOutside c p outside]
  have byte := congrArg (fun v : Vector UInt8 32 => v[k]) coefficientMatches
  exact (c.coefficientLoaded ⟨k, fit⟩).trans (by simpa using byte)

theorem outputValues (base : Val) (s : Cpu) :
    result (values base s) = fields (pointAt s (s.regs.get .rbx)) := by
  have coord (k : Fin 4) : values base s (.output (k.val * 32)) = coordinate (pointAt s (s.regs.get .rbx)) k :=
    (coordinateMemory s _ k).symm
  exact congrFour Crypto.Ed25519.PublicKey.PointWords.mk (coord 0) (coord 1) (coord 2) (coord 3)

end Crypto.Ed25519.PointAdd.X86_64
