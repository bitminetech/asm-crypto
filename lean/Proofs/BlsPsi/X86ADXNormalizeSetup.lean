import Proofs.BlsPsi.X86ADXNormalizeReplay
import Proofs.BlsPsi.X86ADXSelectAdmission
import Proofs.BlsPsi2.X86Pointers

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsPsi2.X86_64 (ripAddress relative_address)

def normalizeArgs : List Instr :=
  [ripAddress .rcx (BitVec.ofInt 64 (x86ADXOneDelta-432)),moveAddress .rdx .rsp 192#64 8]

def zeroArgs : List Instr := [moveAddress .rcx .rsp 240#64 8,clearLo .rax]

def normalStart (s : Cpu) := execute normalizeArgs s
def clearStart (s : Cpu) := execute zeroArgs s

theorem normal_arguments (s : Cpu) (live : s.ms = none) :
    normalStart s = {s with
      regs := (s.regs.set .rcx (s.rip+7#64+BitVec.ofInt 64 (x86ADXOneDelta-432))).set .rdx
        (s.regs.get .rsp+192#64)
      rip := s.rip+15#64} := by
  change step (moveAddress .rdx .rsp 192#64 8)
    (step (ripAddress .rcx (BitVec.ofInt 64 (x86ADXOneDelta-432))) s) = _
  rw [relative_address s .rcx _ live]
  rw [show step (moveAddress .rdx .rsp 192#64 8) _ = _ from lea_reg _ .rdx .rsp 192#64 8 (by exact live)]
  simp (config := {decide := true}) only [Regs.get_set_ne,BitVec.add_assoc]
  rfl

structure ClearArguments (s t : Cpu) : Prop where
  pc : t.rip = s.rip+10#64
  mem : t.mem = s.mem
  count : t.regs.get .rax = 0#64
  pointer : t.regs.get .rcx = s.regs.get .rsp+240#64
  live : t.ms = none
  stable : ∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem clear_arguments (s : Cpu) (live : s.ms = none) : ClearArguments s (clearStart s) := by
  change ClearArguments s (step (clearLo .rax) (step (moveAddress .rcx .rsp 240#64 8) s))
  rw [show step (moveAddress .rcx .rsp 240#64 8) s = _ from lea_reg s .rcx .rsp 240#64 8 live]
  rw [cleared _ .rax (by exact live)]
  refine ⟨?_,rfl,?_,?_,live,?_⟩
  · change s.rip+8#64+2#64 = _; rw [BitVec.add_assoc]; rfl
  · change ((s.regs.set .rcx (s.regs.get .rsp+240#64)).set .rax 0#64).get .rax = 0#64
    exact Regs.get_set_same _ _ _
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rcx),Regs.get_set_same]
  · intro r a b; rw [Regs.get_set_ne _ _ _ _ a.symm,Regs.get_set_ne _ _ _ _ b.symm]

theorem normal_start_replay {base : Val} {c : Invocation base} {s : Cpu}
    (pc : s.rip = base+425#64) (live : s.ms = none) (code : loaded x86ADXInstructions base s) :
    LinkedReplay (wrapper base) c.authority s (localTrace normalizeArgs s) (normalStart s) :=
  walk_local (by decide +kernel : checkPacket 425 normalizeArgs = true) (by decide +kernel) pc code (c.rights .wrapper)
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩ ((congrArg Cpu.ms (normal_arguments s live)).trans live)

theorem clear_start_replay {base : Val} {c : Invocation base} {s : Cpu}
    (pc : s.rip = base+486#64) (live : s.ms = none) (code : loaded x86ADXInstructions base s) :
    LinkedReplay (wrapper base) c.authority s (localTrace zeroArgs s) (clearStart s) :=
  walk_local (by decide +kernel : checkPacket 486 zeroArgs = true) (by decide +kernel) pc code (c.rights .wrapper)
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩ (clear_arguments s live).live

end Crypto.BlsPsi.X86_64.ADX
