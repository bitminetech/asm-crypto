import Proofs.KzgVerifyCellKzgProofBatch.X86PacketFront

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open X86 Crypto.X86_64

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {a : Values}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def setup : Child → Block
  | .flip => .flip
  | .subtract => .subtract
  | .sum => .sum
  | .twist => .twist
  | .check => .check

def args (b : Child) (s : Cpu) := execute (code (setup b)) s
def entered (c : Context) (b : Child) (s : Cpu) := launch c b (args b s)
def enterLog (c : Context) (b : Child) (s : Cpu) :=
  Native.eventsFor (code (setup b)) s ++ trace c b (args b s)
def target (c : Context) (b : Child) := CellRoutine.target (call c.adx b) c.base
def link (c : Context) (b : Child) := CellRoutine.link 5 (call c.adx b) c.base

structure Here (c : Context) (b : Child) (l : Layout) (v : Input) (p : Address) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset (setup b))
  image : Installed c s
  bank : Bank l p s
  packet : s.regs.get .r12 = Assembly.pairs (l.scratch v)
  allow : Grants c (setup b) s
  canonicalCall : canonical (target c b) = true
  push : PermittedAccesses c.auth (args b s) (Calls.call (call c.adx b)) (Calls.callPush (args b s))

variable {b : Child} {p : Address} (h : Here c b l v p s)
include h

theorem Here.arrived :
    (args b s).rip = c.base + BitVec.ofNat 64 (call c.adx b).1 ∧
    (args b s).mem = s.mem ∧ (args b s).regs.get .r12 = Assembly.pairs (l.scratch v) := by
  cases b with
  | flip =>
    obtain ⟨_,m,pc,a,_⟩ := flipArgs_effect s h.bank.live
    change (flipArgs s).rip = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩
  | subtract =>
    obtain ⟨_,m,pc,a,_⟩ := subtractArgs_effect s h.bank.live
    change (subtractArgs s).rip = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩
  | sum =>
    obtain ⟨_,m,pc,a,_⟩ := sumArgs_effect s h.bank.live
    change (sumArgs s).rip = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩
  | twist =>
    obtain ⟨_,m,pc,a,_⟩ := twistArgs_effect s h.bank.live
    change (twistArgs s).rip = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩
  | check =>
    obtain ⟨_,m,pc,a,_⟩ := checkArgs_effect s h.bank.live
    change (checkArgs s).rip = _ ∧ _
    exact ⟨by rw [pc,h.pc,BitVec.add_assoc];rfl,m,a.trans h.packet⟩

theorem Here.bankAfter : Bank l p (args b s) := by
  cases b with
  | flip => exact h.bank.keep (flipArgs_effect s h.bank.live).1
  | subtract => exact h.bank.keep (subtractArgs_effect s h.bank.live).1
  | sum => exact h.bank.keep (sumArgs_effect s h.bank.live).1
  | twist => exact h.bank.keep (twistArgs_effect s h.bank.live).1
  | check => exact h.bank.keep (checkArgs_effect s h.bank.live).1

theorem Here.path : Path c s (enterLog c b s) (entered c b s) := by
  have before := replay (c := c) (setup b) s h.pc h.image h.allow
  have site : Site c b (args b s) :=
    ⟨h.arrived.1,before.keeps_code c.text h.image,h.bankAfter.live,h.canonicalCall,h.push⟩
  exact before.append site.path

theorem Here.paired (g : Here c b l v p t) :
    enterLog c b s = enterLog c b t ∧ (enterLog c b s).length ≤ 4 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans g.bank.sp.symm
  have front : Native.eventsFor (code (setup b)) s = Native.eventsFor (code (setup b)) t := by
    cases b with
    | flip => exact flipArgs_trace s t h.bank.live g.bank.live pc
    | subtract => exact subtractArgs_trace s t h.bank.live g.bank.live pc
    | sum => exact sumArgs_trace s t h.bank.live g.bank.live pc
    | twist => exact twistArgs_trace s t h.bank.live g.bank.live pc
    | check => exact checkArgs_trace s t h.bank.live g.bank.live pc sp
  have callEq : trace c b (args b s) = trace c b (args b t) := by
    rw [trace,trace,h.arrived.1,g.arrived.1,Calls.callPush,Calls.callPush,h.bankAfter.sp,g.bankAfter.sp]
  refine ⟨congrArg₂ List.append front callEq,?_⟩
  rw [enterLog,List.length_append]
  cases b with
  | flip => change 3 ≤ 4;decide
  | subtract => change 4 ≤ 4;decide
  | sum => change 4 ≤ 4;decide
  | twist => change 3 ≤ 4;decide
  | check => change 4 ≤ 4;decide

#print axioms Here.arrived
#print axioms Here.bankAfter
#print axioms Here.path
#print axioms Here.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
