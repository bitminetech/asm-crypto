import Proofs.X25519.X86ScheduledCore
import Proofs.X25519.X86Entry
import Proofs.X25519.X86RoundControl

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Ed25519.Freeze.X86_64 (btr63)

inductive ExtraForm : Instr → Prop where
  | clamp : ExtraForm setHigh
  | dropHigh (r : GPR) : ExtraForm (btr63 r)
  | shift : ExtraForm shiftLimb
  | negate : ExtraForm negateMask
  | conditionalMove (dst src : GPR) : ExtraForm ⟨.cmov .b .q dst (.reg src), 4⟩

theorem extra_accesses {i : Instr} (extra : ExtraForm i) (s : Cpu) :
    siteAccesses s i = some [] := by
  cases extra <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extra_effect {i : Instr} (extra : ExtraForm i) (s : Cpu) (live : s.ms = none) :
    SafeEffect s i [] := by
  refine ⟨?_, ?_⟩
  · cases extra
    all_goals
      simp (config := {decide := true}) [Crypto.X86_64.platformState, setHigh, btr63, shiftLimb, negateMask,
        step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Value.trunc, Value.writeView, Flags.shiftCount]
    all_goals
      have keepD (x y : Val) (count : Nat) (cf overflow af : Bool) (f : Flags) :
          (Flags.shiftFlags .shr .q x y count cf overflow af f).df = f.df := rfl
      first | rfl | split <;> simp [keepD]
  intro m _
  refine ⟨.none, (fun _ hit => False.elim hit), ?_, ?_⟩
  all_goals cases extra
  all_goals
    simp (config := {decide := true}) [Crypto.X86_64.MemoryEffect.apply, setHigh, btr63, shiftLimb,
      negateMask, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.trunc, Value.writeView, Flags.shiftCount]
  all_goals (first | rfl | split <;> rfl)

end Crypto.X25519.Ladder.X86_64
