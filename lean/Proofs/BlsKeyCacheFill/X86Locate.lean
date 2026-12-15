import Proofs.BlsKeyCacheFill.X86Limit

namespace Crypto.BlsKeyCacheFill.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def addresses : List Instr := [loadWord .r14 .r12 8 5, ⟨.imulr .q .r14 (.reg .rbp) none,4⟩,
  ⟨.bin .add .q (.reg .r14) (.reg .rbx),3⟩,⟨.mov .d (.reg .r15) (.imm 152),6⟩,
  ⟨.imulr .q .r15 (.reg .rbp) none,4⟩,⟨.bin .add .q (.reg .r15) (.mem (fromReg .r12 16)),5⟩,
  ⟨.bin .add .q (.reg .r15) (.reg .r12),3⟩]

def statusGate : List Instr := [⟨.bin .cmp .q (.mem (fromReg .r15 0)) (.imm 0),4⟩,⟨.jcc .e 73,2⟩]

theorem locate_bytes : locate = addresses ++ statusGate := by decide +kernel

theorem end_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 433#64) = true) :
    let t := execute checkEnd s
    t.rip = s.rip + (if s.regs.get .rbp < s.regs.get .r13 then 9#64 else 433#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  rw [bounds_bytes.2.2.2]
  simp only [execute,List.foldl_cons,List.foldl_nil,cmp_effect _ _ _ live]
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 6#64 + 424#64) = true
    simpa only [BitVec.add_assoc] using target)]
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,BitVec.lt_def,BitVec.add_assoc,live]
  split <;> simp_all

end Crypto.BlsKeyCacheFill.X86_64
