import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketDispatch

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
variable {b : Child} {p : Address}

def rest (s : State) := s.readReg64 .lr

theorem launch_regs (c : Context) (b : Child) (s : State) :
    let t := launch c b s
    t.pc = target c b ∧ rest t = link c b ∧
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.readReg64 .x1 ∧
    t.readReg64 .x2 = s.readReg64 .x2 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Active (c : Context) (b : Child) (l : Layout) (v : Input) (p : Address) (s : State) : Prop where
  pc : s.pc = target c b
  ret : rest s = link c b
  bank : Bank l p s
  packet : s.readReg64 .x28 = Assembly.pairs (l.scratch v)

attribute [local irreducible] args

theorem Here.active (h : Here c b l v p s) :
    Active c b l v p (entered c b s) := by
  have bank := h.bankAfter
  obtain ⟨pc,ret,sp,key,work,ptr,out,_⟩ := launch_regs c b (args b s)
  exact ⟨pc,ret,⟨sp.trans bank.sp,key.trans bank.key,work.trans bank.work,
    out.trans bank.out,bank.live⟩,ptr.trans h.arrived.2.2⟩

theorem Here.memory (h : Here c b l v p s) :
    (entered c b s).mem = s.mem := by
  exact h.arrived.2.1

theorem Here.flip (h : Here c .flip l v p s) :
    let t := entered c .flip s
    t.readReg64 .x0 = (slot (l.scratch v) 268704 144).base ∧
    t.readReg64 .x1 = Assembly.pairs (l.scratch v) + 584#64 := by
  obtain ⟨_,_,_,_,_,_,_,a,b,_⟩ := launch_regs c .flip (args .flip s)
  obtain ⟨_,_,_,_,d,e⟩ := flipArgs_effect s
  rw [h.bank.work,BitVec.add_assoc] at d
  rw [h.packet] at e
  dsimp only [entered]
  rw [a,b]
  unfold args
  exact ⟨d,e⟩

#print axioms launch_regs
#print axioms Here.active
#print axioms Here.memory
#print axioms Here.flip
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
