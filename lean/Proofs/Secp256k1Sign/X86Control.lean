import Proofs.Secp256k1Sign.X86ExitTrace

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

def seedControl : List Instr :=
  [⟨.bin .xor .d (.reg .rbx) (.reg .rbx),2⟩,⟨.un .inc .d (.reg .rbx),2⟩,
   ⟨.mov .d (.reg .rdx) (.imm 97),5⟩,⟨.mov .d (.reg .r13) (.imm 17),6⟩,
   ⟨.bin .xor .d (.reg .r12) (.reg .r12),3⟩]

def countControl : List Instr :=
  [⟨.un .dec .d (.reg .r13),3⟩,⟨.jcc .e 0x346,6⟩]

def retryControl : List Instr :=
  [⟨.bin .xor .d (.reg .rbx) (.reg .rbx),2⟩,
   ⟨.mov .d (.reg .rdx) (.imm 33),5⟩,⟨.jmp (.rel (-0x40b#64)),5⟩]

theorem control_bytes (os) : span os 169 5 = seedControl ∧ span os 207 2 = countControl ∧
    span os 365 3 = retryControl := by cases os <;> decide +kernel

structure ControlFrame (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .r12 → r ≠ .r13 → r ≠ .rbx → r ≠ .rdx → t.regs.get r = s.regs.get r

structure Header (s t : Cpu) (seed : Bool) : Prop where
  frame : ControlFrame s t
  count : t.regs.get .r13 = if seed then 17 else s.regs.get .r13
  winner : t.regs.get .r12 = if seed then 0 else s.regs.get .r12
  sep : t.regs.get .rbx = if seed then 1 else 0
  size : t.regs.get .rdx = if seed then 97 else 33
  pc : t.rip = s.rip + if seed then 18#64 else -0x3ff#64

theorem header_effect (s : Cpu) (seed : Bool) (live : s.ms = none)
    (target : seed = false → canonical (s.rip - 0x3ff#64) = true) :
    Header s (runOps (if seed then seedControl else retryControl) s) seed := by
  cases seed <;> simp only [seedControl,retryControl,Bool.false_eq_true,if_false,if_true,runOps,
    List.foldl_cons,List.foldl_nil]
  all_goals simp (config := {decide := true}) [X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Regs.get_set_same,Regs.get_set_ne,Value.writeView,Flags.addResult,
    BitVec.add_assoc,BitVec.sub_eq_add_neg] at target ⊢
  all_goals try simp [Cpu.setRipChecked,target]
  all_goals refine ⟨⟨rfl,rfl,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try
    intro r a b c d
    simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  all_goals simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,Value.trunc,Size.mask]

structure Counted (s t : Cpu) (n : Nat) : Prop where
  frame : ControlFrame s t
  count : t.regs.get .r13 = BitVec.ofNat 64 n
  winner : t.regs.get .r12 = s.regs.get .r12
  pc : t.rip = s.rip + if n = 0 then 0x34f#64 else 9#64

theorem count_effect (s : Cpu) (n : Fin 17) (count : s.regs.get .r13 = BitVec.ofNat 64 (n.val+1))
    (live : s.ms = none) (target : canonical (s.rip + 0x34f#64) = true) :
    Counted s (runOps countControl s) n.val := by
  simp only [countControl,runOps,List.foldl_cons,List.foldl_nil]
  rw [step_jcc]
  · simp (config := {decide := true}) [X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,
      Cpu.setReg,Cpu.getReg,Cpu.setRip,Cpu.setFlags,Value.writeView,
      count,BitVec.add_assoc]
    refine ⟨⟨rfl,rfl,?_⟩,?_,?_,?_⟩
    · intro r a b c d; simp [Regs.get_set_ne,Ne.symm b]
    · simp [Regs.get_set_same]
      revert n
      intro i _
      exact (show ∀ j : Fin 17, Value.trunc .d
        (Flags.subResult .d (Value.trunc .d (BitVec.ofNat 64 (j.val + 1))) 1#64) =
        BitVec.ofNat 64 j.val by decide +kernel) i
    · simp [Regs.get_set_ne]
    · have flag : Cc.e.eval (Flags.dec .d (Value.trunc .d (BitVec.ofNat 64 (n.val + 1))) s.flags) =
          decide (n.val = 0) := by
        have test : ∀ j : Fin 17, Cc.e.eval (Flags.dec .d
            (Value.trunc .d (BitVec.ofNat 64 (j.val + 1))) default) = decide (j.val = 0) := by decide +kernel
        exact test n
      rw [flag]
      split <;> simp_all
  · simp [X86.step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cpu.writeOperand]
  · simp [X86.step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cpu.writeOperand,BitVec.add_assoc,target]

theorem header_public (seed : Bool) {s t : Cpu} (pc : s.rip = t.rip) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace (if seed then seedControl else retryControl) s =
      parentTrace (if seed then seedControl else retryControl) t := by
  cases seed <;> simp (config := {decide := true}) [seedControl,retryControl,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,vs,vt,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,pc]

theorem count_public {s t : Cpu} (pc : s.rip = t.rip) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace countControl s = parentTrace countControl t := by
  simp (config := {decide := true}) [countControl,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,vs,vt,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Cpu.setFlags,pc]

end Crypto.Secp256k1.Sign.X86_64
