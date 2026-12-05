import Proofs.KzgFrInverse.X86PowerSetup
import Proofs.HMACSHA256.X86Return

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64
  (returnCode restoredState return_run restored_register restored_stack_and_link restored_live)
open Crypto.BlsG1Neg.X86_64 (CopyOutcome)
open Crypto.X86_64 (savedReg)

def resultCursors : List Instr :=
  [⟨.lea .q .rcx { base := some .rsp }, 4⟩, ⟨.lea .q .rdx { base := some .rbx }, 3⟩]

theorem exit_decode :
    (decoded x86InverseInstructions).map (fun instructions =>
      (instructions.filter (fun item => 0x1a ≤ item.1)).map Prod.snd) = some (returnCode 8#64 4) ∧
    [powerAt 0xe0, powerAt 0xe4] = resultCursors.map some ∧
    (decoded x86PowerInstructions).map (fun instructions =>
      (instructions.filter (fun item => 0x11f ≤ item.1)).map Prod.snd) = some (returnCode 72#64 4) := by
  decide +kernel

theorem result_cursors (s : Cpu) (live : s.ms = none) :
    let out := execute resultCursors s
    out.regs.get .rcx = s.regs.get .rsp ∧ out.regs.get .rdx = s.regs.get .rbx ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.rip = s.rip + 7#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  have one (u : Cpu) (inReg outReg : GPR) (width : Nat) (alive : u.ms = none) :
      step ⟨.lea .q outReg { base := some inReg }, width⟩ u =
        {u with regs := u.regs.set outReg (u.regs.get inReg), rip := u.rip + BitVec.ofNat 64 width} := by
    rw [step_lea _ _ _ alive rfl]
    simp [Ea.addr, Ea.offset, Value.writeView_q]
  simp only [resultCursors, execute, List.foldl_cons, List.foldl_nil]
  rw [one s .rsp .rcx 4 live, one _ .rbx .rdx 3 (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, live]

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

end Crypto.Kzg.FrInverse.X86_64
