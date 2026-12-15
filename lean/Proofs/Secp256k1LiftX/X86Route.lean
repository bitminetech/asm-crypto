import Proofs.Secp256k1LiftX.X86Phase

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)

def actionBound : Action → Nat
  | .call i => callBound i
  | .block part _ => (phaseCode part).length

def ActionEvents (base : BitVec 64) (a : Authority) (s : Cpu) : Action → List Crypto.X86_64.Event → Prop
  | .call i, events => CallEvents base a s i events
  | .block part next, events => ∃ u, PhaseAt base s part next u ∧ events = phaseTrace part u

theorem ActionEvents.block {base : BitVec 64} {a : Authority} {s : Cpu} {u : Cpu} (part : Phase) (next : Nat)
    (start : Registers base s u) (site : u.rip = base + BitVec.ofNat 64 (phaseOffset part))
    (final : Registers base s (execute (phaseCode part) u))
    (after : (execute (phaseCode part) u).rip = base + BitVec.ofNat 64 next) :
    ActionEvents base a s (.block part next) (phaseTrace part u) :=
  ⟨u,⟨start,site,after,final.live⟩,rfl⟩

theorem ActionEvents.public_trace {base : BitVec 64} {a b : Authority} {s t : Cpu} {act p q}
    (first : Invocation base a s) (second : Invocation base b t) (same : work s = work t)
    (left : ActionEvents base a s act p) (right : ActionEvents base b t act q) : p = q := by
  cases act with
  | call i => exact CallEvents.public_trace first second same left right
  | block part next =>
    obtain ⟨u,x,rfl⟩ := left
    obtain ⟨v,y,rfl⟩ := right
    exact x.public_trace y same

theorem ActionEvents.bound {base : BitVec 64} {a : Authority} {s : Cpu} {act p} (h : ActionEvents base a s act p) :
    p.length ≤ actionBound act := by
  cases act with
  | call i => exact CallEvents.bound h
  | block part next =>
    obtain ⟨u,_,rfl⟩ := h
    exact Nat.le_of_eq (parent_trace_length (phaseCode part) u)

inductive Recorded (base : BitVec 64) (a : Authority) (s : Cpu) : List Action → List Crypto.X86_64.Event → Prop
  | nil : Recorded base a s [] []
  | cons {act acts p q} (first : ActionEvents base a s act p) (later : Recorded base a s acts q) :
      Recorded base a s (act :: acts) (p ++ q)

theorem Recorded.single {base : BitVec 64} {a : Authority} {s : Cpu} {act p} (h : ActionEvents base a s act p) :
    Recorded base a s [act] p := by
  simpa only [List.append_nil] using Recorded.cons h .nil

theorem Recorded.append {base : BitVec 64} {a : Authority} {s : Cpu} {left right p q}
    (x : Recorded base a s left p) (y : Recorded base a s right q) :
    Recorded base a s (left ++ right) (p ++ q) := by
  induction x with
  | nil => exact y
  | cons first _ ih => rw [List.append_assoc]; exact .cons first ih

theorem Recorded.public_trace {base : BitVec 64} {a b : Authority} {s t : Cpu} {acts p q}
    (first : Invocation base a s) (second : Invocation base b t) (same : work s = work t)
    (left : Recorded base a s acts p) (right : Recorded base b t acts q) : p = q := by
  induction left generalizing q with
  | nil => cases right; rfl
  | cons head _ ih =>
    cases right with
    | cons event later =>
      exact congrArg₂ List.append (ActionEvents.public_trace first second same head event) (ih later)

theorem Recorded.bound {base : BitVec 64} {a : Authority} {s : Cpu} {acts events} (h : Recorded base a s acts events) :
    events.length ≤ (acts.map actionBound).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons head _ ih =>
    rw [List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add head.bound ih

theorem CallList.record {base : BitVec 64} {a : Authority} {s : Cpu} {indices events} (h : CallList base a s indices events) :
    Recorded base a s (indices.map Action.call) events := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons first ih

def afterRoot (valid : Bool) := if valid then 331 else 563
def afterParity (keepY : Bool) := if keepY then 526 else 453

def rootActions (valid : Bool) : List Action :=
  [0,1,2,3,4,5].map Action.call ++ [.block .root (afterRoot valid)]

def parityActions (keepY : Bool) : List Action :=
  [.block (.init true) (argumentOffset 6),.call 6,.block (.copy true) 441,.block .parity (afterParity keepY)]

def negateActions : List Action := [.block (.init false) (argumentOffset 7),.call 7]
def outputActions : List Action := [.block (.copy false) 558,.block .success 563]

def actions (valid keepY : Bool) : List Action :=
  rootActions valid ++ if valid then parityActions keepY ++ (if keepY then [] else negateActions) ++ outputActions else []

def arithmeticBound := (actions true false |>.map actionBound).sum

theorem actions_bound (valid keepY : Bool) :
    ((actions valid keepY).map actionBound).sum ≤ arithmeticBound := by
  cases valid <;> cases keepY <;> decide +kernel

end Crypto.Secp256k1.LiftX.X86_64
