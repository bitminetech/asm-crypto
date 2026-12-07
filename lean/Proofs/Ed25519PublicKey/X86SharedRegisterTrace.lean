import Proofs.Ed25519PublicKey.X86LinkedReplay
import Proofs.Ed25519PublicKey.X86SharedCallerTrace
import Proofs.Ed25519PublicKey.X86SharedSHAFragment

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64

theorem linkedCall {windows base authority routine decoder image address s disp}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch windows base routine v)
    (view : MachineSeedCallView decoder image address authority s (step (seedCall disp) s) disp) :
    LinkedReplay windows base authority s [(s.rip, seedCall disp, seedCallAccess s)] (step (seedCall disp) s) :=
  .step routine ((fetch s).symm.trans view.fetched) (.direct disp view.live) view.grant (.nil _)

theorem blockObservation_eq_scalar (code : List Instr) (s : Cpu) :
    blockObservation code s = observeScalarCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => exact congrArg (List.cons (s.rip, i, (Crypto.BlsFpNeg.X86_64.localAccesses s i).getD [])) (ih (step i s))

theorem twoRegisterMoves_observed {s t : Cpu} (a b c d : GPR)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation [⟨.mov .q (.reg a) (.reg b), 3⟩, ⟨.mov .q (.reg c) (.reg d), 3⟩] s =
      blockObservation [⟨.mov .q (.reg a) (.reg b), 3⟩, ⟨.mov .q (.reg c) (.reg d), 3⟩] t := by
  let i : Instr := ⟨.mov .q (.reg a) (.reg b), 3⟩
  have after (u : Cpu) (live : u.ms = none) : (step i u).rip = u.rip + 3#64 := by
    simp [i, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg]
  change [(s.rip, i, []), ((step i s).rip, _, [])] = [(t.rip, i, []), ((step i t).rip, _, [])]
  rw [after s ls, after t lt, pc]

end Crypto.Ed25519.PublicKey.X86_64
