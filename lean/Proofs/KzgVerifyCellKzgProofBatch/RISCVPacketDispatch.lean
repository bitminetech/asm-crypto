import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketFront

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

def setup : Child → Block
  | .flip => .flip
  | .subtract => .subtract
  | .sum => .sum
  | .twist => .twist
  | .check => .check

def args (b : Child) (s : CPU) := execute (code (setup b)) s
def entered (c : Context) (b : Child) (s : CPU) := launch c b (args b s)
def enterLog (c : Context) (b : Child) (s : CPU) :=
  observations (code (setup b)) s ++ trace c b (args b s)
def target (c : Context) (b : Child) := CellRoutine.target (call b) c.base
def link (c : Context) (b : Child) := CellRoutine.link 4 (call b) c.base

structure Here (c : Context) (b : Child) (l : Layout) (v : Input) (p : Address) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset (setup b))
  image : Installed c s
  bank : Bank l p s
  packet : s.reg 26 = Assembly.pairs (l.scratch v)
  allow : Grants c (setup b) s

variable {b : Child} {p : Address} (h : Here c b l v p s)
include h

theorem Here.arrived :
    (args b s).pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    (args b s).mem = s.mem ∧ (args b s).reg 26 = Assembly.pairs (l.scratch v) := by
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

theorem Here.bankAfter (pre : b ≠ .check) : Bank l p (args b s) := by
  cases b with
  | flip => exact h.bank.keep (flipArgs_effect s).1
  | subtract => exact h.bank.keep (subtractArgs_effect s).1
  | sum => exact h.bank.keep (sumArgs_effect s).1
  | twist => exact h.bank.keep (twistArgs_effect s).1
  | check => exact False.elim (pre rfl)

theorem Here.path : Path c s (enterLog c b s) (entered c b s) := by
  have before := replay (c := c) (setup b) s h.pc h.image h.allow
  have site : Site c b (args b s) :=
    ⟨h.arrived.1,Blocks.keep before h.image⟩
  exact before.append site.path

theorem Here.paired (g : Here c b l v p t) :
    enterLog c b s = enterLog c b t ∧ (enterLog c b s).length ≤ 7 := by
  have pc := h.pc.trans g.pc.symm
  have front : observations (code (setup b)) s = observations (code (setup b)) t := by
    cases b with
    | flip => exact flipArgs_trace s t pc
    | subtract => exact subtractArgs_trace s t pc
    | sum => exact sumArgs_trace s t pc
    | twist => exact twistArgs_trace s t pc
    | check => exact checkArgs_trace s t pc
  have callEq : trace c b (args b s) = trace c b (args b t) := by
    rw [trace,trace,h.arrived.1,g.arrived.1]
  refine ⟨congrArg₂ List.append front callEq,?_⟩
  rw [enterLog,List.length_append]
  cases b with
  | flip => change 5 ≤ 7;decide
  | subtract => change 6 ≤ 7;decide
  | sum => change 6 ≤ 7;decide
  | twist => change 4 ≤ 7;decide
  | check => change 7 ≤ 7;decide

#print axioms Here.arrived
#print axioms Here.bankAfter
#print axioms Here.path
#print axioms Here.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
