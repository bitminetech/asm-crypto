import Proofs.KzgRecoverCellsAndKzgProofs.X86SpectralFields

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
open Transform (Back)
open Transforms (Step)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

variable {c : Context} {b : Step} {s t : Cpu}

attribute [local irreducible] args launch

private theorem back_keep (c : Context) (b : Step) (z : Cpu)
    (live : z.ms = none) (ret : Back (Calls.entered (call c.adx b) c.base z) t) :
    Keep b s z → Keep b s t := by
  intro k
  obtain ⟨_,stack,active,r0,r1,r2,r3,r4,r5⟩ := ret
  simp (config := {decide := true}) [Calls.entered,Regs.get_set_ne,BitVec.sub_add_cancel] at stack r0 r1 r2 r3 r4 r5
  obtain ⟨top,kr0,kr1,kr2,kr3,kr4,kr5,last⟩ := k
  exact ⟨stack.trans top,r0.trans kr0,r1.trans kr1,r2.trans kr2,r3.trans kr3,
    r4.trans kr4,r5.trans kr5,active.trans (live.symm.trans last)⟩

theorem Ready.returned (h : Ready c b s) (ret : Back (launch c b s) t) :
    t.rip = resume c b ∧ Keep b s t := by
  have keep := (setup c b s h.live h.pc).1
  refine ⟨ret.pc.trans h.fields.2.2.2.2.2.1,?_⟩
  unfold launch at ret
  exact back_keep c b _ (keep.2.2.2.2.2.2.2.trans h.live) ret keep

theorem Ready.pushed (h : Ready c b s) :
    (launch c b s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume c b) := by
  obtain ⟨keep,mem,_⟩ := setup c b s h.live h.pc
  rw [launch,Calls.entered]
  simp only [keep.1,mem,resume]

#print axioms Ready.returned
#print axioms Ready.pushed
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
