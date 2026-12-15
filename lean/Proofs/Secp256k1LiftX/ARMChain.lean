import Proofs.Secp256k1LiftX.ARMCallPath

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.ARM64 (fieldRun fieldCode)

def fieldTrace (op : FieldOp) (v : State) := Crypto.HMACSHA256.ARM64.decodedEvents (fieldCode op) v

inductive Body (base : BitVec 64) (i : CallIndex) (v : State) : List Crypto.ARM64.Imported.InstructionObservation → Prop
  | field (op : FieldOp) (kind : (plan i).op = .field op)
      (live : (fieldRun op v).status = .Running) :
      Body base i v (fieldTrace op v)
  | power (child : Crypto.Secp256k1.ModPow.ARM64.Invocation (powerBase base)) (index : i = 4)
      (cpu : child.cpu = powerView base v)
      (exp : Crypto.Secp256k1.ModPow.ARM64.exponentInput child.cpu = LiftX.exponent) :
      Body base i v child.trace

def CallEvents (base : BitVec 64) (s : State) (i : CallIndex) (events : List Crypto.ARM64.Imported.InstructionObservation) : Prop :=
  ∃ u v started body,
    Engine base s u (before (keyX s) i) ∧ u.pc = base + BitVec.ofNat 64 (argumentOffset i) ∧
    EnteredCall i base u v ∧ LinkedExecution (imageAt base) s started v ∧
    Body base i v body ∧ events = entryTrace i u ++ body

inductive CallList (base : BitVec 64) (s : State) : List CallIndex → List Crypto.ARM64.Imported.InstructionObservation → Prop
  | nil : CallList base s [] []
  | cons {i indices head rest} (first : CallEvents base s i head)
      (later : CallList base s indices rest) :
      CallList base s (i :: indices) (head ++ rest)

private theorem power_index : ∀ i : CallIndex, (plan i).op = .power → i = 4 := by decide +kernel

theorem Invocation.run_call {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace} (i : CallIndex)
    (path : LinkedExecution (imageAt base) s trace u)
    (e : Engine base s u (before (keyX s) i))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    ∃ t events, LinkedExecution (imageAt base) u events t ∧ CallEvents base s i events ∧
      Engine base s t (afterCall (keyX s) i) ∧ t.pc = base + BitVec.ofNat 64 (linkOffset i) := by
  obtain ⟨prep,entry⟩ := c.enter_path i path e.regs site
  have started := path.append prep
  cases kind : (plan i).op with
  | field op =>
    obtain ⟨body,engine,pc⟩ := c.run_field started e site entry op kind
    exact ⟨_,_,prep.append body,⟨u,_,_,_,e,site,entry,started,
      .field op kind engine.regs.live,rfl⟩,engine,pc⟩
  | power =>
    have index := power_index i kind
    subst i
    obtain ⟨t,child,body,engine,pc,cpu,exp⟩ := c.run_power started e site entry
    exact ⟨t,_,prep.append body,⟨u,_,_,_,e,site,entry,started,.power child rfl cpu exp,rfl⟩,engine,pc⟩

theorem Invocation.run_root {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace}
    (path : LinkedExecution (imageAt base) s trace u)
    (e : Engine base s u (staged (keyX s)))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset 0)) :
    ∃ t events, LinkedExecution (imageAt base) u events t ∧ CallList base s [0,1,2,3,4,5] events ∧
      Engine base s t (throughRoot (keyX s)) ∧ t.pc = base + BitVec.ofNat 64 (linkOffset 5) := by
  obtain ⟨v0,tr0,run0,event0,e0,site0⟩ := c.run_call 0 path e site
  have path0 := path.append run0
  obtain ⟨v1,tr1,run1,event1,e1,site1⟩ := c.run_call 1 path0 e0 site0
  have path1 := path0.append run1
  obtain ⟨v2,tr2,run2,event2,e2,site2⟩ := c.run_call 2 path1 e1 site1
  have path2 := path1.append run2
  obtain ⟨v3,tr3,run3,event3,e3,site3⟩ := c.run_call 3 path2 e2 site2
  have path3 := path2.append run3
  obtain ⟨v4,tr4,run4,event4,e4,site4⟩ := c.run_call 4 path3 e3 site3
  have path4 := path3.append run4
  obtain ⟨v5,tr5,run5,event5,e5,site5⟩ := c.run_call 5 path4 e4 site4
  exact ⟨v5,_,(run0.append (run1.append (run2.append (run3.append (run4.append (run5.append (LinkedExecution.nil _ e5.regs.live))))))),(.cons event0 (.cons event1 (.cons event2 (.cons event3 (.cons event4 (.cons event5 .nil)))))),e5,site5⟩

end Crypto.Secp256k1.LiftX.ARM64
