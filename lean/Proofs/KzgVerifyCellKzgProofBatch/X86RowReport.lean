import Proofs.KzgVerifyCellKzgProofBatch.X86RowEdge

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows.Edge

open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)

def report (proof : Bool) (s : Cpu) := execute (code (.reject proof)) s

structure Failed (c : Context) (proof : Bool) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset (.reject proof))
  image : Installed c s
  live : s.ms = none
  target : canonical (c.base + 2327#64) = true
  rights : Grants c (.reject proof) s

variable {c : Context} {proof : Bool} {s t : Cpu}

theorem Failed.effect (h : Failed c proof s) :
    let u := report proof s
    u.regs.get .rax = (if proof then 14 else 13) ∧
    u.rip = c.base + BitVec.ofNat 64 (Blocks.offset .restore) ∧
    u.regs.get .rsp = s.regs.get .rsp ∧ u.mem = s.mem ∧ u.ms = none := by
  cases proof <;> simp only [report,execute,code,List.foldl_cons,List.foldl_nil]
  all_goals
    rw [step_mov_reg_imm .d .rax _ (show Live s from h.live)]
    rw [step_jmp_rel _ (by exact h.live) (by simp only [h.pc,BitVec.add_assoc]; exact h.target)]
    refine ⟨rfl,?_,rfl,rfl,h.live⟩
    simp only [h.pc,BitVec.add_assoc]
    rfl

theorem Failed.path (h : Failed c proof s) :
    Path c s (Native.eventsFor (code (.reject proof)) s) (report proof s) :=
  replay _ s h.pc h.image h.rights

theorem Failed.paired (h : Failed c proof s) (g : Failed c proof t) :
    ∃ log, Path c s log (report proof s) ∧ Path c t log (report proof t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have eq : Native.eventsFor (code (.reject proof)) s = Native.eventsFor (code (.reject proof)) t := by
    cases proof <;> simp only [code,Native.eventsFor]
    all_goals
      rw [step_mov_reg_imm .d .rax _ (show Live s from h.live),
        step_mov_reg_imm .d .rax _ (show Live t from g.live)]
      simp only [pc]
      rfl
  refine ⟨_,h.path,eq.symm ▸ g.path,?_⟩
  cases proof <;> rfl

#print axioms Failed.effect
#print axioms Failed.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows.Edge
