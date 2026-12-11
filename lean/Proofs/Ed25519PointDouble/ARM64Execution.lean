import Proofs.Ed25519PointDouble.ARM64Sequence
import Proofs.Ed25519PointEncode.ARM64Platform

namespace Crypto.Ed25519.PointDouble.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PointEncode (fields coordinate WellFormed)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose platformStraightLine platformFromABI)

set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

def stageBudget (n : Nat) : Nat :=
  if bound : n < 14 then
    4 + childBound (stage ⟨n, bound⟩).operation
  else 0

def budget : Nat → Nat
  | 0 => 34
  | n + 1 => budget n + stageBudget n

theorem capturePlatform {base : Word} (c : Invocation base) :
    NativeABIFields c.cpu (captured c.cpu) := by
  have shaped : captured c.cpu = runDecoded entryCode c.cpu := (captureShape c.cpu).symm
  rw [shaped]
  exact platformStraightLine entryCode c.cpu (by decide +kernel)

theorem childPlatform {base : Word} {c : Invocation base} {s out : State} {i : Cursor}
    (trace : ChildTrace c s out i) : NativeABIFields s out := by
  have args := platformStraightLine (argumentCode i) s (by fin_cases i <;> decide +kernel)
  have branch : NativeABIFields (prepared i s) (childEntry i s) := ⟨rfl, rfl, rfl, rfl⟩
  exact platformCompose (platformCompose args branch) (platformFromABI trace.abi)

structure Progress {base : Word} (c : Invocation base) (n : Nat) where
  cpu : State
  history : Fin (n + 1) → Values
  start : history 0 = values (captured c.cpu)
  current : history (Fin.last n) = values cpu
  advances : ∀ k : Fin n, ∀ range : k.val < 14,
    (stage ⟨k.val,range⟩).Relation (history k.castSucc (stage ⟨k.val,range⟩).left)
      (history k.castSucc (stage ⟨k.val,range⟩).right) (history k.succ (stage ⟨k.val,range⟩).dst) ∧
    ∀ slot, slot.Valid → slot ≠ (stage ⟨k.val,range⟩).dst → history k.succ slot = history k.castSucc slot
  index : AtIndex c n cpu
  platform : NativeABIFields c.cpu cpu
  status : 0 < n → cpu.readReg64 .x0 = 0
  events : List InstructionObservation
  execution : LinkedExecution (image base) c.cpu events cpu
  cost : events.length ≤ budget n

theorem progress {base : Word} (c : Invocation base) (n : Nat) (within : n ≤ 14) :
    Nonempty (Progress c n) := by
  induction n with
  | zero =>
    obtain ⟨events, run, count, indexed, _⟩ := captureBoundary c
    exact ⟨⟨_, fun _ => values (captured c.cpu), rfl, rfl, fun k => k.elim0,
      indexed, capturePlatform c, fun h => (by omega : False).elim, events, run, count.le⟩⟩
  | succ n ih =>
    obtain ⟨prior⟩ := ih (by omega)
    let i : Cursor := ⟨n, by omega⟩
    obtain ⟨out, step, indexed, events, run, count, _⟩ := nextStage i prior.index
    let h : Fin (n+1+1) → Values := Fin.lastCases (values out) prior.history
    refine ⟨⟨out, h, ?_, Fin.lastCases_last .., ?_, indexed, platformCompose prior.platform (childPlatform step), fun _ => step.status,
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
      have limit : stageBudget n = 4 + childBound (stage i).operation :=
        dif_pos i.isLt
      rw [List.length_append, count, budget, limit]
      exact Nat.add_le_add prior.cost (Nat.add_le_add_left step.bound _)

private theorem congrFour {A B : Type} (f : A → A → A → A → B)
    {a b c d e g h i : A} (ha : a = e) (hb : b = g) (hc : c = h) (hd : d = i) :
    f a b c d = f e g h i := by cases ha; cases hb; cases hc; cases hd; rfl

theorem captureValues {base : Word} (c : Invocation base) :
    Crypto.Ed25519.PointDouble.captured (values (captured c.cpu)) = fields (pointAt c.cpu (inputRegion c.cpu).base) := by
  have coord (k : Fin 4) : values (captured c.cpu) (.local (k.val * 32)) =
      coordinate (pointAt c.cpu (inputRegion c.cpu).base) k := by
    rw [coordinateMemory]
    exact congrArg Crypto.X25519.Add.Words.bytes (captureWords c k)
  exact congrFour Crypto.Ed25519.PublicKey.PointWords.mk (coord 0) (coord 1) (coord 2) (coord 3)

theorem outputValues (s : State) :
    result (values s) = fields (pointAt s (s.readReg64 .x19)) := by
  have coord (k : Fin 4) : values s (.output (k.val * 32)) = coordinate (pointAt s (s.readReg64 .x19)) k :=
    (coordinateMemory s _ k).symm
  exact congrFour Crypto.Ed25519.PublicKey.PointWords.mk (coord 0) (coord 1) (coord 2) (coord 3)

end Crypto.Ed25519.PointDouble.ARM64
