import Proofs.KzgFrPow.X86SetupGrants
import Proofs.HMACSHA256.X86Return
import Proofs.X25519Mul.X86Public

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrMul.X86_64 (DataPermitted restore_grants)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots release_step releaseFrame restoreSlot pop_step popInstruction)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrPow.X86_64 (empty_step_grant)
open Crypto.HMACSHA256.X86_64 (restoredState return_run restored_register restored_stack_and_link restored_live)
open Crypto.X86_64 (savedReg)

theorem return_grants {a : Authority} (bottom : Val) (off : Nat) (s : Cpu) (frame : Val)
    (live : s.ms = none) (stack : s.regs.get .rsp + frame = bottom + BitVec.ofNat 64 off)
    (aligned : off % 8 = 0)
    (rights : ∀ j, off ≤ j → j % 8 = 0 → j + 8 ≤ off + 56 →
      DataPermitted a ⟨false, bottom + BitVec.ofNat 64 j, 8⟩) :
    DataGrants a (returnCode frame 4) s := by
  refine ⟨empty_step_grant _ _ _ rfl, ?_⟩
  change DataGrants a (returnSlots.map popInstruction ++ [returnInstr])
    (step ⟨.bin .add .q (.reg .rsp) (.imm frame), 4⟩ s)
  rw [release_step s frame 4 live]
  have atFrame : (releaseFrame s frame 4).regs.get .rsp = bottom + BitVec.ofNat 64 off := by
    simpa only [releaseFrame, Regs.get_set_same] using stack
  exact restore_grants returnSlots bottom off _ live atFrame (by decide) aligned rights

theorem restore_public (slots : List (GPR × Nat)) {s t : Cpu} (live : s.ms = none) (live' : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (safe : ∀ r ∈ slots, r.1 ≠ .rsp) :
    publicEvents (slots.map popInstruction ++ [returnInstr]) s =
      publicEvents (slots.map popInstruction ++ [returnInstr]) t := by
  induction slots generalizing s t with
  | nil =>
    change [(s.rip, returnInstr, [(⟨false, s.regs.get .rsp, 8⟩ : Crypto.ARM64.Imported.DataAccess)])] =
      [(t.rip, returnInstr, [(⟨false, t.regs.get .rsp, 8⟩ : Crypto.ARM64.Imported.DataAccess)])]
    rw [pc, sp]
  | cons slot tail ih =>
    simp only [List.map_cons, List.cons_append, publicEvents, pop_step _ _ live, pop_step _ _ live']
    have event (u : Cpu) :
        localAccesses u (popInstruction slot) = some [⟨false, u.regs.get .rsp, 8⟩] := rfl
    have head : (s.rip, popInstruction slot, (localAccesses s (popInstruction slot)).getD []) =
        (t.rip, popInstruction slot, (localAccesses t (popInstruction slot)).getD []) := by
      rw [event, event, pc, sp]
    have after := ih (s := restoreSlot s slot) (t := restoreSlot t slot) live live'
      (by simp only [restoreSlot, pc])
      (by rw [restoreSlot, restoreSlot, Regs.get_set_ne _ _ _ _ (safe _ List.mem_cons_self),
            Regs.get_set_ne _ _ _ _ (safe _ List.mem_cons_self), Regs.get_set_same, Regs.get_set_same, sp])
      (fun r member => safe r (List.mem_cons_of_mem _ member))
    exact congrArg₂ List.cons head after

theorem return_public {s t : Cpu} (frame : Val) (live : s.ms = none) (live' : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents (returnCode frame 4) s = publicEvents (returnCode frame 4) t := by
  have after := restore_public returnSlots (s := releaseFrame s frame 4) (t := releaseFrame t frame 4)
    live live' (by simp only [releaseFrame, pc]) (by simp only [releaseFrame, Regs.get_set_same, sp]) (by decide)
  let op : Instr := ⟨.bin .add .q (.reg .rsp) (.imm frame), 4⟩
  change (s.rip, op, ([] : List Crypto.ARM64.Imported.DataAccess)) ::
    publicEvents (returnSlots.map popInstruction ++ [returnInstr]) (step op s) =
    (t.rip, op, []) :: publicEvents (returnSlots.map popInstruction ++ [returnInstr]) (step op t)
  rw [show step op s = _ from release_step s frame 4 live,
    show step op t = _ from release_step t frame 4 live', pc, after]

theorem execute_return (s : Cpu) (frame : Val) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + frame + 48#64)) = true) :
    let out := execute (returnCode frame 4) s
    out.regs.get .rsp = s.regs.get .rsp + frame + 56#64 ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp + frame + 48#64) ∧
      out.mem = s.mem ∧ out.ms = none ∧
      ∀ i : Fin 6, out.regs.get (savedReg i) =
        s.mem.readSize .q (s.regs.get .rsp + frame + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  have effect : execute (returnCode frame 4) s = restoredState s frame 4 := return_run s frame 4 live target
  rw [effect]
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link s frame 4
  exact ⟨stack, pc, memory, (restored_live s frame 4).trans live, restored_register s frame 4⟩

end Crypto.Kzg.BlobToPoly.X86_64
