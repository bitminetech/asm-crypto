import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketDispatch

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

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
variable {b : Child} {p : Address}

def rest (s : CPU) := s.reg 1

theorem launch_regs (c : Context) (b : Child) (s : CPU) :
    let t := launch c b s
    t.pc = target c b ∧ rest t = link c b ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 22 = s.reg 22 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 23 = s.reg 23 ∧
    t.reg 10 = s.reg 10 ∧
    t.reg 11 = s.reg 11 ∧
    t.reg 12 = s.reg 12 := by
  simp (config := {decide := true}) [launch,Calls.entered,CPU.reg,CPU.put,rest,link,target]

structure Active (c : Context) (b : Child) (l : Layout) (v : Input) (p : Address) (s : CPU) : Prop where
  pc : s.pc = target c b
  ret : rest s = link c b
  bank : Bank l p s
  packet : s.reg 26 = Assembly.pairs (l.scratch v)

attribute [local irreducible] args

theorem Here.active (h : Here c b l v p s) (pre : b ≠ .check) :
    Active c b l v p (entered c b s) := by
  have bank := h.bankAfter pre
  obtain ⟨pc,ret,sp,key,work,ptr,out,_⟩ := launch_regs c b (args b s)
  exact ⟨pc,ret,⟨sp.trans bank.sp,key.trans bank.key,work.trans bank.work,
    out.trans bank.out⟩,ptr.trans h.arrived.2.2⟩

theorem Here.memory (h : Here c b l v p s) :
    (entered c b s).mem = s.mem := by
  exact h.arrived.2.1

theorem Here.flip (h : Here c .flip l v p s) :
    let t := entered c .flip s
    t.reg 10 = (slot (l.scratch v) 268704 144).base ∧
    t.reg 11 = Assembly.pairs (l.scratch v) + 584#64 := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
