import X86.Theorems
import Proofs.AES128GHASH.X86.Decoding
import Proofs.ChaCha20.X86Round

open AES128GHASH.Image

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def latch : List Instr := [⟨.un .dec .d (.reg .rbx), 2⟩, ⟨.jcc .ne (-70#64), 2⟩]
def nextCount (s : Cpu) : Val := Flags.subResult .d (Value.trunc .d (s.regs.get .rbx)) 1

theorem latch_decodes :
    ((x86_64.filter fun (off, _) => 0xc9 ≤ off && off < 0xcd).map Prod.snd).mapM
      x86DecodeGhash = some latch := by decide +kernel

def decrement : Instr := ⟨.un .dec .d (.reg .rbx), 2⟩
def repeatBranch : Instr := ⟨.jcc .ne (-70#64), 2⟩

theorem decrement_step (s : Cpu) (live : s.ms = none) :
    X86.step decrement s =
      ((s.setFlags (Flags.dec .d (Value.trunc .d (s.regs.get .rbx)) s.flags)).setReg .d .rbx
        (nextCount s)).setRip (s.rip + 2#64) :=
  step_dec_reg .d .rbx live

set_option maxRecDepth 8192 in
theorem latch_effect (s : Cpu) (live : s.ms = none) (canonicalTarget : canonical (s.rip - 66#64) = true) :
    let out := execute latch s
    out.rip = (if Value.isZero .d (nextCount s) then s.rip + 4#64 else s.rip - 66#64) ∧
      out.regs.get .rbx = Value.trunc .d (nextCount s) ∧
      out.mem = s.mem ∧ out.ms = none ∧ ∀ r ≠ .rbx, out.regs.get r = s.regs.get r := by
  let decremented := X86.step decrement s
  have lowered := decrement_step s live
  have stepping : decremented.rip = s.rip + 2#64 := (congrArg Cpu.rip lowered).trans rfl
  have running : decremented.ms = none := (congrArg Cpu.ms lowered).trans live
  have zero : decremented.flags.zf = Value.isZero .d (nextCount s) :=
    (congrArg (fun cpu : Cpu => cpu.flags.zf) lowered).trans rfl
  have target : decremented.rip + 2#64 + (-70#64) = s.rip - 66#64 := by
    rw [stepping, BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    rfl
  have fall : decremented.rip + 2#64 = s.rip + 4#64 := by rw [stepping, BitVec.add_assoc]; rfl
  have branch := step_jcc (len := 2) .ne (-70#64) running (fun _ => by
    change canonical (decremented.rip + 2#64 + (-70#64)) = true
    rwa [target])
  have shape : execute latch s = X86.step repeatBranch decremented := rfl
  dsimp only
  rw [shape]
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [show X86.step repeatBranch decremented = _ from branch]
  have lowers : decremented.regs.get .rbx = Value.trunc .d (nextCount s) := by
    rw [show decremented = _ from lowered]
    simp only [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Regs.get_set_same, Bool.false_eq_true, if_false]
  have kept (r : GPR) (different : r ≠ .rbx) : decremented.regs.get r = s.regs.get r := by
    rw [show decremented = _ from lowered]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm different)
  refine ⟨?_, lowers, (congrArg Cpu.mem lowered).trans rfl, running, kept⟩
  change (if Cc.ne.eval decremented.flags then decremented.rip + 2#64 + (-70#64) else decremented.rip + 2#64) = _
  rw [target, fall]
  simp only [Cc.eval, zero]
  cases Value.isZero .d (nextCount s) <;> rfl

theorem latch_direction (s : Cpu) (live : s.ms = none) (canonicalTarget : canonical (s.rip - 66#64) = true) :
    (execute latch s).flags.df = s.flags.df := by
  let lowered := X86.step decrement s
  have dec := decrement_step s live
  have running : lowered.ms = none := (congrArg Cpu.ms dec).trans live
  have pc : lowered.rip = s.rip + 2#64 := (congrArg Cpu.rip dec).trans rfl
  have target : lowered.rip + 2#64 + (-70#64) = s.rip - 66#64 := by
    rw [pc, BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    rfl
  have branch := step_jcc (len := 2) .ne (-70#64) running (fun _ => by
    change canonical (lowered.rip + 2#64 + (-70#64)) = true
    rwa [target])
  have proof : (execute latch s).flags = lowered.flags :=
    (congrArg Cpu.flags branch).trans rfl
  exact (congrArg Flags.df proof).trans ((congrArg (fun cpu : Cpu => cpu.flags.df) dec).trans rfl)

#print axioms latch_effect
end AES128GHASH.X86_64
