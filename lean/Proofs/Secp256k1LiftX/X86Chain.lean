import Proofs.Secp256k1LiftX.X86CallPath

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
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.X86_64 (fieldRun fieldCode)

def fieldTrace (op : FieldOp) (v : Cpu) := Crypto.X86_64.LocalReplay.observe (fieldCode op) v

inductive Body (base : BitVec 64) (i : CallIndex) (v : Cpu) : List Crypto.X86_64.Event → Prop
  | field (op : FieldOp) (kind : (plan i).op = .field op)
      (live : (fieldRun op v).ms = none) :
      Body base i v (fieldTrace op v)
  | power (child : Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base)) (index : i = 4)
      (cpu : child.cpu = v)
      (exp : Crypto.Secp256k1.ModPow.X86_64.initialExp child.cpu = LiftX.exponent) :
      Body base i v child.trace

def CallEvents (base : BitVec 64) (a : Authority) (s : Cpu) (i : CallIndex) (events : List Crypto.X86_64.Event) : Prop :=
  ∃ u v started body,
    Engine base s u (before (keyX s) i) ∧ u.rip = base + BitVec.ofNat 64 (argumentOffset i) ∧
    EnteredCall i base u v ∧ LinkedReplay (family base) a s started v ∧
    Body base i v body ∧ events = entryTrace i u ++ body

inductive CallList (base : BitVec 64) (a : Authority) (s : Cpu) : List CallIndex → List Crypto.X86_64.Event → Prop
  | nil : CallList base a s [] []
  | cons {i indices head rest} (first : CallEvents base a s i head)
      (later : CallList base a s indices rest) :
      CallList base a s (i :: indices) (head ++ rest)

private theorem power_index : ∀ i : CallIndex, (plan i).op = .power → i = 4 := by decide +kernel

theorem Invocation.run_call {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace} (i : CallIndex)
    (path : LinkedReplay (family base) a s trace u)
    (e : Engine base s u (before (keyX s) i))
    (site : u.rip = base + BitVec.ofNat 64 (argumentOffset i)) :
    ∃ t events, LinkedReplay (family base) a u events t ∧ CallEvents base a s i events ∧
      Engine base s t (afterCall (keyX s) i) ∧ t.rip = base + BitVec.ofNat 64 (linkOffset i) := by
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

theorem Invocation.run_root {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace}
    (path : LinkedReplay (family base) a s trace u)
    (e : Engine base s u (staged (keyX s)))
    (site : u.rip = base + BitVec.ofNat 64 (argumentOffset 0)) :
    ∃ t events, LinkedReplay (family base) a u events t ∧ CallList base a s [0,1,2,3,4,5] events ∧
      Engine base s t (throughRoot (keyX s)) ∧ t.rip = base + BitVec.ofNat 64 (linkOffset 5) := by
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
  exact ⟨v5,_,(run0.append (run1.append (run2.append (run3.append (run4.append (run5.append (.nil _))))))),(.cons event0 (.cons event1 (.cons event2 (.cons event3 (.cons event4 (.cons event5 .nil)))))),e5,site5⟩

end Crypto.Secp256k1.LiftX.X86_64
