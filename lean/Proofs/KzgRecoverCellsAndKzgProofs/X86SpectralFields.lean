import Proofs.KzgRecoverCellsAndKzgProofs.X86SpectralLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
open Transforms (Step)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {c : Context} {b : Step} {s u : Cpu}

def target (c : Context) (b : Step) := CellRoutine.target (call c.adx b) c.base
def resume (c : Context) (b : Step) := CellRoutine.link 5 (call c.adx b) c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c b s) :
    let t := launch c b s
    t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rdi = values b s ∧
    t.regs.get .rsi = order c ∧
    t.regs.get .rdx = table b s ∧
    t.regs.get .rcx = direction c b ∧
    t.mem.readSize .q (t.regs.get .rsp) = resume c b ∧ t.rip = Spectral.target c b := by
  obtain ⟨keep,_,_,a,d,e,f⟩ := setup c b s h.live h.pc
  have fields (z : Cpu) :
      let t := Calls.entered (call c.adx b) c.base z
      t.regs.get .rsp = z.regs.get .rsp - 8#64 ∧
      t.regs.get .rdi = z.regs.get .rdi ∧ t.regs.get .rsi = z.regs.get .rsi ∧ t.regs.get .rdx = z.regs.get .rdx ∧
      t.regs.get .rcx = z.regs.get .rcx ∧
      t.mem.readSize .q (t.regs.get .rsp) = resume c b ∧ t.rip = Spectral.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,Spectral.target,Regs.get_set_ne,Crypto.X86_64.read64_write64]
  obtain ⟨stack,aa,dd,ee,ff,rest⟩ := fields (args c b s)
  exact ⟨stack.trans (congrArg (· - 8#64) keep.1),aa.trans a,dd.trans d,ee.trans e,ff.trans f,rest⟩

#print axioms Ready.fields
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
