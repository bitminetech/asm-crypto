import Proofs.KzgRecoverCellsAndKzgProofs.X86ParseSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows

open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (record)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

def lowResult (s : Cpu) :=
  (s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.regs.get .rax)) s.undefBit.1 s.flags)).setRip
    (s.rip + 2#64)

theorem low_effect (s : Cpu) (live : s.ms = none) : X86.step ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩ s = lowResult s := by
  simp [lowResult,X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.getReg]

def gated (s : Cpu) :=
  { lowResult s with
    rip := s.rip + if s.regs.get .rax = 0 then 8#64
           else 1121#64 }

theorem gate (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 1121#64) = true)
    (value : s.regs.get .rax = 0 ∨ s.regs.get .rax = 10) :
    execute (code .result) s = gated s := by
  simp only [code,execute,List.foldl_cons,List.foldl_nil,low_effect _ live]
  rw [step_jcc _ _ (by exact live) (fun _ => by simp only [lowResult,Cpu.setRip,BitVec.add_assoc];exact target)]
  rcases value with ok | bad <;> simp (config := {decide := true}) [*,gated,lowResult,Cc.eval,
      Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      BitVec.add_assoc]

theorem gate_log (s : Cpu) (live : s.ms = none) :
    rangeEvents (code .result) s = record s.rip (code .result) [[],[]] := by
  simp only [code,record,rangeEvents,low_effect _ live]
  rfl

#print axioms gate
#print axioms gate_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
