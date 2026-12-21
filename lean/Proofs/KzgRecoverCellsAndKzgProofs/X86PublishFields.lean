import Proofs.KzgRecoverCellsAndKzgProofs.X86PublishLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Publish
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {c : Context} {s u : Cpu}

def target (c : Context) := CellRoutine.target (call c.adx) c.base
def resume (c : Context) := CellRoutine.link 5 (call c.adx) c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c s) :
    let t := launch c s
    t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rdi = s.regs.get .rbx ∧
    t.regs.get .rsi = s.regs.get .r13 + 262144#64 ∧
    t.regs.get .rdx = s.regs.get .rbp ∧
    t.regs.get .rcx = s.regs.get .r14 ∧
    t.regs.get .r8 = s.regs.get .r15 ∧
    t.mem.readSize .q (t.regs.get .rsp) = resume c ∧ t.rip = Publish.target c := by
  obtain ⟨keep,_,_,a,d,e,f,g⟩ := setup c s h.live h.pc
  have fields (z : Cpu) :
      let t := Calls.entered (call c.adx) c.base z
      t.regs.get .rsp = z.regs.get .rsp - 8#64 ∧
      t.regs.get .rdi = z.regs.get .rdi ∧ t.regs.get .rsi = z.regs.get .rsi ∧ t.regs.get .rdx = z.regs.get .rdx ∧
      t.regs.get .rcx = z.regs.get .rcx ∧ t.regs.get .r8 = z.regs.get .r8 ∧
      t.mem.readSize .q (t.regs.get .rsp) = resume c ∧ t.rip = Publish.target c := by
    simp (config := {decide := true}) [Calls.entered,resume,Publish.target,Regs.get_set_ne,Crypto.X86_64.read64_write64]
  obtain ⟨stack,aa,dd,ee,ff,gg,rest⟩ := fields (args c s)
  exact ⟨stack.trans (congrArg (· - 8#64) keep.1),aa.trans a,dd.trans d,ee.trans e,ff.trans f,gg.trans g,rest⟩

theorem Ready.pushed (h : Ready c s) :
    (launch c s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume c) := by
  obtain ⟨keep,mem,_⟩ := setup c s h.live h.pc
  rw [launch,Calls.entered]
  simp only [keep.1,mem,resume]

#print axioms Ready.pushed
#print axioms Ready.fields
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Publish
