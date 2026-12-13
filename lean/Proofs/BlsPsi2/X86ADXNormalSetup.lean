import Proofs.BlsPsi2.X86ADXAfterNeg
import Proofs.BlsPsi2.X86ADXNormalizeReplay

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsPsi2.X86Memory (lea_reg)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

def normalStart (s : Cpu) := execute normalizeArgs s
def clearStart (s : Cpu) := execute zeroArgs s

theorem normal_arguments (s : Cpu) (live : s.ms = none) :
    Arguments s (normalStart s) 14#64 ∧
      (normalStart s).regs.get .rcx = s.rip+40779#64 ∧
      (normalStart s).regs.get .rdx = s.regs.get .rbx+192#64 := by
  simp only [normalStart,normalizeArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [relative_address s .rcx _ live]
  rw [show step (moveAddress .rdx .rbx 192 7) _ = _ from lea_reg _ .rdx .rbx 192 7 (by exact live)]
  constructor
  · constructor <;> simp (config := {decide := true}) only [Regs.get_set_ne,BitVec.add_assoc] <;>
      first | rfl | exact live
  · simp (config := {decide := true}) only [Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]
    exact ⟨rfl,rfl⟩

theorem clear_arguments (s : Cpu) (live : s.ms = none) :
    Arguments s (clearStart s) 9#64 ∧
      (clearStart s).regs.get .rax = 0#64 ∧
      (clearStart s).regs.get .rcx = s.regs.get .rbx+240#64 := by
  simp only [clearStart,zeroArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [show step (moveAddress .rcx .rbx 240 7) s = _ from lea_reg s .rcx .rbx 240 7 live]
  rw [cleared _ .rax (by exact live)]
  constructor
  · constructor <;> simp (config := {decide := true}) only [Regs.get_set_ne,BitVec.add_assoc] <;>
      first | rfl | exact live
  · simp (config := {decide := true}) only [Regs.get_set_ne,Regs.get_set_same,true_and]
    rfl

theorem normal_start_replay {base : Val} {c : Invocation base} {s : Cpu}
    (pc : s.rip = base+269#64) (live : s.ms = none)
    (code : Crypto.X86_64.FieldReplay.loaded x86ShaInstructions base s) :
    LinkedReplay (wrapper base) c.authority s (localTrace normalizeArgs s) (normalStart s) :=
  walk_local normalize_args_code (by decide +kernel) pc code (c.rights .wrapper)
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩ (normal_arguments s live).1.live

theorem clear_start_replay {base : Val} {c : Invocation base} {s : Cpu}
    (pc : s.rip = base+347#64) (live : s.ms = none)
    (code : Crypto.X86_64.FieldReplay.loaded x86ShaInstructions base s) :
    LinkedReplay (wrapper base) c.authority s (localTrace zeroArgs s) (clearStart s) :=
  walk_local zero_args_code (by decide +kernel) pc code (c.rights .wrapper)
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩ (clear_arguments s live).1.live

end Crypto.BlsPsi2.X86_64.ADX
