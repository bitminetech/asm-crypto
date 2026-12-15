import Proofs.BlsKeyCacheFill.X86Addresses
import Proofs.BlsKeyCacheFill.Comparison
namespace Crypto.BlsKeyCacheFill.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def compareStart : List Instr := [⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]
def compareWord (off : Val) (width : Nat) : List Instr :=
  [loadWord .r8 .r15 (off+8#64) 4, ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .r14 off)),width⟩,
    ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩]
def compareEnd : List Instr := [⟨.jcc .e 307,6⟩]

theorem compare_bytes : compareKey = compareStart ++ compareWord 0 3 ++ compareWord 8 4 ++
    compareWord 16 4 ++ compareWord 24 4 ++ compareWord 32 4 ++ compareWord 40 4 ++ compareEnd :=
  by decide +kernel

def tag (s : Cpu) := s.mem.readSize .q (s.regs.get .r15)

theorem status_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 79#64) = true) :
    let t := execute statusGate s
    t.rip = s.rip + (if tag s = 0#64 then 79#64 else 6#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  have test : step ⟨.bin .cmp .q (.mem (fromReg .r15 0)) (.imm 0),4⟩ s =
      {s with flags := Flags.sub .q (tag s) 0 s.flags,rip := s.rip + 4#64} := by
    simp [tag,fromReg,step,Cpu.stopped,live,Cpu.readOperand,Cpu.setFlags,Cpu.setRip,
      wellFormed2,Operand.isMem,Cpu.readMem,Ea.addr,Ea.offset]
  simp only [statusGate,execute,List.foldl_cons,List.foldl_nil,test]
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 4#64 + 2#64 + 73#64) = true
    simpa only [BitVec.add_assoc] using target)]
  have eq : Cc.e.eval (Flags.sub .q (tag s) 0 s.flags) = (tag s == 0#64) := by
    simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc_q]
  simp only [eq,beq_iff_eq,BitVec.add_assoc,live]
  split <;> exact ⟨rfl,trivial,trivial,trivial⟩
end Crypto.BlsKeyCacheFill.X86_64
