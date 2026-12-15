import Proofs.Secp256k1LiftX.ARMPhase

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)

def actionBound : Action → Nat
  | .call i => callBound i
  | .block part _ => (phaseCode part).length

def ActionEvents (base : BitVec 64) (s : State) : Action → List Crypto.ARM64.Imported.InstructionObservation → Prop
  | .call i, events => CallEvents base s i events
  | .block part next, events => ∃ u, PhaseAt base s part next u ∧ events = phaseTrace part u

theorem ActionEvents.block {base : BitVec 64} {s : State} {u : State} (part : Phase) (next : Nat)
    (start : Registers base s u) (site : u.pc = base + BitVec.ofNat 64 (phaseOffset part))
    (final : Registers base s (runDecoded (phaseCode part) u))
    (after : (runDecoded (phaseCode part) u).pc = base + BitVec.ofNat 64 next) :
    ActionEvents base s (.block part next) (phaseTrace part u) :=
  ⟨u,⟨start,site,after,final.live,final.stack.trans start.stack.symm⟩,rfl⟩

theorem ActionEvents.public_trace {base : BitVec 64} {s t : State} {act p q}
    (first : Invocation base s) (second : Invocation base t) (same : work s = work t)
    (left : ActionEvents base s act p) (right : ActionEvents base t act q) : p = q := by
  cases act with
  | call i => exact CallEvents.public_trace first second same left right
  | block part next =>
    obtain ⟨u,x,rfl⟩ := left
    obtain ⟨v,y,rfl⟩ := right
    exact x.public_trace y same

theorem ActionEvents.bound {base : BitVec 64} {s : State} {act p} (h : ActionEvents base s act p) :
    p.length ≤ actionBound act := by
  cases act with
  | call i => exact CallEvents.bound h
  | block part next =>
    obtain ⟨u,_,rfl⟩ := h
    exact Nat.le_of_eq (Crypto.HMACSHA256.ARM64.decodedEvents_length (phaseCode part) u)

inductive Recorded (base : BitVec 64) (s : State) : List Action → List Crypto.ARM64.Imported.InstructionObservation → Prop
  | nil : Recorded base s [] []
  | cons {act acts p q} (first : ActionEvents base s act p) (later : Recorded base s acts q) :
      Recorded base s (act :: acts) (p ++ q)

theorem Recorded.single {base : BitVec 64} {s : State} {act p} (h : ActionEvents base s act p) :
    Recorded base s [act] p := by
  simpa only [List.append_nil] using Recorded.cons h .nil

theorem Recorded.append {base : BitVec 64} {s : State} {left right p q}
    (x : Recorded base s left p) (y : Recorded base s right q) :
    Recorded base s (left ++ right) (p ++ q) := by
  induction x with
  | nil => exact y
  | cons first _ ih => rw [List.append_assoc]; exact .cons first ih

theorem Recorded.public_trace {base : BitVec 64} {s t : State} {acts p q}
    (first : Invocation base s) (second : Invocation base t) (same : work s = work t)
    (left : Recorded base s acts p) (right : Recorded base t acts q) : p = q := by
  induction left generalizing q with
  | nil => cases right; rfl
  | cons head _ ih =>
    cases right with
    | cons event later =>
      exact congrArg₂ List.append (ActionEvents.public_trace first second same head event) (ih later)

theorem Recorded.bound {base : BitVec 64} {s : State} {acts events} (h : Recorded base s acts events) :
    events.length ≤ (acts.map actionBound).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons head _ ih =>
    rw [List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add head.bound ih

theorem CallList.record {base : BitVec 64} {s : State} {indices events} (h : CallList base s indices events) :
    Recorded base s (indices.map Action.call) events := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons first ih

def afterRoot (valid : Bool) := if valid then 312 else 444
def afterParity (keepY : Bool) := if keepY then 416 else 384

def rootActions (valid : Bool) : List Action :=
  [0,1,2,3,4,5].map Action.call ++ [.block .root (afterRoot valid)]

def parityActions (keepY : Bool) : List Action :=
  [.block (.init true) (argumentOffset 6),.call 6,.block (.copy true) 372,.block .parity (afterParity keepY)]

def negateActions : List Action := [.block (.init false) (argumentOffset 7),.call 7]
def outputActions : List Action := [.block (.copy false) 440,.block .success 444]

def actions (valid keepY : Bool) : List Action :=
  rootActions valid ++ if valid then parityActions keepY ++ (if keepY then [] else negateActions) ++ outputActions else []

def arithmeticBound := (actions true false |>.map actionBound).sum

theorem actions_bound (valid keepY : Bool) :
    ((actions valid keepY).map actionBound).sum ≤ arithmeticBound := by
  cases valid <;> cases keepY <;> decide +kernel

end Crypto.Secp256k1.LiftX.ARM64
