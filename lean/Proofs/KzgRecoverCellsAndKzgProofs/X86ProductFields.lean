import Proofs.KzgRecoverCellsAndKzgProofs.X86ProductLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
open Crypto.Baseline (Address)
open Pointwise (Stage)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {c : Context} {b : Stage} {s u : Cpu}

def target (c : Context) (b : Stage) := CellRoutine.target (call c.adx b) c.base
def resume (c : Context) (b : Stage) := CellRoutine.link 5 (call c.adx b) c.base

attribute [local irreducible] args

theorem Ready.fields (h : Ready c b s) :
    let t := launch c b s
    t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rdi = left b s ∧
    t.regs.get .rsi = right b s ∧
    t.regs.get .rdx = dest s ∧
    t.mem.readSize .q (t.regs.get .rsp) = resume c b ∧ t.rip = Products.target c b := by
  obtain ⟨keep,_,_,a,d,e⟩ := setup c b s h.live h.pc
  have fields (z : Cpu) :
      let t := Calls.entered (call c.adx b) c.base z
      t.regs.get .rsp = z.regs.get .rsp - 8#64 ∧
      t.regs.get .rdi = z.regs.get .rdi ∧ t.regs.get .rsi = z.regs.get .rsi ∧ t.regs.get .rdx = z.regs.get .rdx ∧
      t.mem.readSize .q (t.regs.get .rsp) = resume c b ∧ t.rip = Products.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,Products.target,Regs.get_set_ne,Crypto.X86_64.read64_write64]
  obtain ⟨stack,aa,dd,ee,rest⟩ := fields (args c b s)
  exact ⟨stack.trans (congrArg (· - 8#64) keep.1),aa.trans a,dd.trans d,ee.trans e,rest⟩

theorem Ready.public (h : Ready c b s) (k : Ready c b u)
    (stack : s.regs.get .rsp = u.regs.get .rsp)
    (hl : left b s = left b u) (hr : right b s = right b u) (hd : dest s = dest u) :
    let t := launch c b s
    let z := launch c b u
    t.regs.get .rsp = z.regs.get .rsp ∧
    t.regs.get .rdi = z.regs.get .rdi ∧ t.regs.get .rsi = z.regs.get .rsi ∧
    t.mem.readSize .q (t.regs.get .rsp) = z.mem.readSize .q (z.regs.get .rsp) ∧
    t.regs.get .rdx = z.regs.get .rdx := by
  obtain ⟨sp,a,d,e,f,_⟩ := h.fields
  obtain ⟨zp,aa,dd,ee,ff,_⟩ := k.fields
  dsimp only
  rw [f,ff,sp,zp,stack,a,aa,hl,d,dd,hr,e,ee,hd]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms Ready.fields
#print axioms Ready.public
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
