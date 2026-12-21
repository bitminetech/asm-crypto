import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketFront

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {a : Values}

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

def setup : Child → Block
  | .flip => .flip
  | .subtract => .subtract
  | .sum => .sum
  | .twist => .twist
  | .check => .check

def args (b : Child) (s : State) := runDecoded (code (setup b)) s
def entered (c : Context) (b : Child) (s : State) := launch c b (args b s)
def enterLog (c : Context) (b : Child) (s : State) :=
  decodedEvents (code (setup b)) s ++ trace c b (args b s)
def target (c : Context) (b : Child) := CellRoutine.target (call b) c.base
def link (c : Context) (b : Child) := CellRoutine.link 4 (call b) c.base

structure Here (c : Context) (b : Child) (l : Layout) (v : Input) (p : Address) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset (setup b))
  image : Installed c s
  bank : Bank l p s
  packet : s.readReg64 .x28 = Assembly.pairs (l.scratch v)

variable {b : Child} {p : Address} (h : Here c b l v p s)
include h

theorem Here.arrived :
    (args b s).pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    (args b s).mem = s.mem ∧ (args b s).readReg64 .x28 = Assembly.pairs (l.scratch v) := by
  cases b with
  | flip =>
    obtain ⟨_,m,pc,a,_⟩ := flipArgs_effect s
    change (flipArgs s).pc = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩
  | subtract =>
    obtain ⟨_,m,pc,a,_⟩ := subtractArgs_effect s
    change (subtractArgs s).pc = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩
  | sum =>
    obtain ⟨_,m,pc,a,_⟩ := sumArgs_effect s
    change (sumArgs s).pc = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩
  | twist =>
    obtain ⟨_,m,pc,a,_⟩ := twistArgs_effect s
    change (twistArgs s).pc = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩
  | check =>
    obtain ⟨_,m,pc,a,_⟩ := checkArgs_effect s
    change (checkArgs s).pc = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩

theorem Here.bankAfter : Bank l p (args b s) := by
  cases b with
  | flip => exact h.bank.keep (flipArgs_effect s).1
  | subtract => exact h.bank.keep (subtractArgs_effect s).1
  | sum => exact h.bank.keep (sumArgs_effect s).1
  | twist => exact h.bank.keep (twistArgs_effect s).1
  | check => exact h.bank.keep (checkArgs_effect s).1

theorem Here.path : Path c s (enterLog c b s) (entered c b s) := by
  have before := replay (c := c) (setup b) s h.pc h.image h.bankAfter.live
  have site : Site c b (args b s) :=
    ⟨h.arrived.1,Blocks.keep before h.image,h.bankAfter.live⟩
  exact before.append site.path

theorem Here.paired (g : Here c b l v p t) :
    enterLog c b s = enterLog c b t ∧ (enterLog c b s).length ≤ 5 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans g.bank.sp.symm
  have front : decodedEvents (code (setup b)) s = decodedEvents (code (setup b)) t := by
    cases b with
    | flip => exact flipArgs_trace s t pc sp
    | subtract => exact subtractArgs_trace s t pc sp
    | sum => exact sumArgs_trace s t pc sp
    | twist => exact twistArgs_trace s t pc sp
    | check => exact checkArgs_trace s t pc sp
  have callEq : trace c b (args b s) = trace c b (args b t) := by
    rw [trace,trace,h.bankAfter.sp,g.bankAfter.sp]
  refine ⟨congrArg₂ List.append front callEq,?_⟩
  rw [enterLog,List.length_append]
  cases b with
  | flip => change 4 ≤ 5;decide
  | subtract => change 5 ≤ 5;decide
  | sum => change 5 ≤ 5;decide
  | twist => change 3 ≤ 5;decide
  | check => change 5 ≤ 5;decide

#print axioms Here.arrived
#print axioms Here.bankAfter
#print axioms Here.path
#print axioms Here.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
