import Proofs.KzgRecoverCellsAndKzgProofs.X86FactorLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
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
    t.regs.get .rdi = (match b with
      | .mul => s.regs.get .r13 + (s.mem.readSize .q (s.regs.get .rsp + 16#64) <<< 5) + 1576960#64 | .sub => s.regs.get .r13 + (s.mem.readSize .q (s.regs.get .rsp + 16#64) <<< 5) + 1576960#64 - 32#64
      | .last => s.regs.get .r13 + 1576960#64 | .neg => s.regs.get .r13 + 1582112#64) ∧
    t.regs.get .rsi = (match b with
      | .mul => s.regs.get .r13 + 1582080#64 | .sub => s.regs.get .r13 + 1582112#64
      | .last => s.regs.get .r12 | .neg => s.regs.get .r13 + 1576960#64) ∧
    (b ≠ .neg → t.regs.get .rdx = (match b with | .sub => s.regs.get .r13 + (s.mem.readSize .q (s.regs.get .rsp + 16#64) <<< 5) + 1576960#64 | _ => s.regs.get .r13 + 1582112#64)) ∧
    t.mem.readSize .q (t.regs.get .rsp) = resume c b ∧ t.rip = FactorCall.target c b := by
  obtain ⟨keep,_,_,a,d,e⟩ := setup c b s h.live h.pc
  have fields (z : Cpu) :
      let t := Calls.entered (call c.adx b) c.base z
      t.regs.get .rsp = z.regs.get .rsp - 8#64 ∧
      t.regs.get .rdi = z.regs.get .rdi ∧ t.regs.get .rsi = z.regs.get .rsi ∧ t.regs.get .rdx = z.regs.get .rdx ∧
      t.mem.readSize .q (t.regs.get .rsp) = resume c b ∧ t.rip = FactorCall.target c b := by
    simp (config := {decide := true}) [Calls.entered,resume,FactorCall.target,Regs.get_set_ne,Crypto.X86_64.read64_write64]
  obtain ⟨stack,aa,dd,ee,rest⟩ := fields (args c b s)
  cases b <;> exact ⟨stack.trans (congrArg (· - 8#64) keep.1),aa.trans a,dd.trans d,fun eq => ee.trans (e eq),rest⟩

theorem Ready.public (h : Ready c b s) (k : Ready c b u)
    (stack : s.regs.get .rsp = u.regs.get .rsp)
    (h0 : s.regs.get .r13 = u.regs.get .r13)
    (h1 : s.regs.get .r12 = u.regs.get .r12)
    (h2 : s.mem.readSize .q (s.regs.get .rsp + 16#64) = u.mem.readSize .q (u.regs.get .rsp + 16#64)) :
    let t := launch c b s
    let z := launch c b u
    t.regs.get .rsp = z.regs.get .rsp ∧
    t.regs.get .rdi = z.regs.get .rdi ∧ t.regs.get .rsi = z.regs.get .rsi ∧
    t.mem.readSize .q (t.regs.get .rsp) = z.mem.readSize .q (z.regs.get .rsp) ∧
    (b ≠ .neg → t.regs.get .rdx = z.regs.get .rdx) := by
  obtain ⟨sp,a,d,e,f,_⟩ := h.fields
  obtain ⟨zp,aa,dd,ee,ff,_⟩ := k.fields
  dsimp only
  rw [f,ff,sp,zp,stack,a,aa,d,dd]
  refine ⟨rfl,?_,?_,rfl,fun ne => ?_⟩
  · cases b <;> simp only [h0,h2]
  · cases b <;> simp only [h0,h1]
  · rw [e ne,ee ne]
    cases b <;> simp only [h0,h2]

#print axioms Ready.fields
#print axioms Ready.public
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
