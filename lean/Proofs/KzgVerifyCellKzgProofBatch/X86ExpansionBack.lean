import Proofs.KzgVerifyCellKzgProofBatch.X86ExpansionReverse

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

variable {c : Context} {b : Step} {s t : Cpu}

attribute [local irreducible] args launch

private theorem back_keep (c : Context) (b : Step) (z : Cpu)
    (live : z.ms = none) (ret : Back (Calls.entered (call c.adx b) c.base z) t) :
    Arrays.Keep z t := by
  obtain ⟨_,stack,active,r0,r1,r2,r3,r4,r5⟩ := ret
  simp (config := {decide := true}) [Calls.entered,Regs.get_set_ne,BitVec.sub_add_cancel] at stack r0 r1 r2 r3 r4 r5
  exact ⟨stack,r0,r1,r2,r3,r4,r5,active.trans live.symm⟩

theorem Ready.returned (h : Ready c b s) (ret : Back (launch c b s) t) :
    t.rip = resume c b ∧ Arrays.Keep s t := by
  have keep := (setup c b s h.live h.pc).1
  refine ⟨ret.pc.trans h.fields.2.2.2.2.1,keep.trans ?_⟩
  unfold launch at ret
  exact back_keep c b _ (keep.2.2.2.2.2.2.2.trans h.live) ret

theorem Ready.pushed (h : Ready c b s) :
    (launch c b s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume c b) := by
  obtain ⟨keep,mem,_⟩ := setup c b s h.live h.pc
  rw [launch,Calls.entered]
  simp only [keep.1,mem,resume]

#print axioms Ready.returned
#print axioms Ready.pushed
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
