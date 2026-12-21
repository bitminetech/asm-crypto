import Proofs.KzgVerifyCellKzgProofBatch.X86PacketDispatch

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

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
variable {b : Child} {p : Address}

def rest (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp)

theorem launch_regs (c : Context) (b : Child) (s : Cpu) :
    let t := launch c b s
    t.rip = target c b ∧ rest t = link c b ∧
    t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rdi = s.regs.get .rdi ∧
    t.regs.get .rsi = s.regs.get .rsi ∧
    t.regs.get .rdx = s.regs.get .rdx := by
  simp (config := {decide := true}) [launch,Calls.entered,Regs.get_set_ne,rest,link,target,read64_write64]

structure Active (c : Context) (b : Child) (l : Layout) (v : Input) (p : Address) (s : Cpu) : Prop where
  pc : s.rip = target c b
  ret : rest s = link c b
  bank : Bank l (p - 8#64) s
  packet : s.regs.get .r12 = Assembly.pairs (l.scratch v)

attribute [local irreducible] args

theorem Here.active (h : Here c b l v p s) :
    Active c b l v p (entered c b s) := by
  have bank := h.bankAfter
  obtain ⟨pc,ret,sp,key,work,ptr,_⟩ := launch_regs c b (args b s)
  exact ⟨pc,ret,⟨by rw [entered,sp,bank.sp],key.trans bank.key,work.trans bank.work,
    bank.live⟩,ptr.trans h.arrived.2.2⟩

theorem Here.memory (h : Here c b l v p s) :
    (byteView (entered c b s).mem) = (byteView s.mem).write64 (p - 8#64) (link c b) := by
  simp only [entered,launch,Calls.entered,h.bankAfter.sp,h.arrived.2.1,byteView_write64,link]

theorem Here.flip (h : Here c .flip l v p s) :
    let t := entered c .flip s
    t.regs.get .rdi = (slot (l.scratch v) 268704 144).base ∧
    t.regs.get .rsi = Assembly.pairs (l.scratch v) + 584#64 := by
  obtain ⟨_,_,_,_,_,_,a,b,_⟩ := launch_regs c .flip (args .flip s)
  obtain ⟨_,_,_,_,d,e⟩ := flipArgs_effect s h.bank.live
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
