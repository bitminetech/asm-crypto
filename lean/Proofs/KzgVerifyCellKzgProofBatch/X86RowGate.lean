import Proofs.KzgVerifyCellKzgProofBatch.X86PointWrites
import Proofs.BlsAggregate.X86Gate

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (record)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

def raw (k : Rows) : BitVec 64 := if k = .cells then 10 else 5

def delta : Rows → BitVec 64
  | .commitments => 2018
  | .cells => 1712
  | .proofs => 1690

def lowResult (s : Cpu) :=
  (s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.regs.get .rax)) s.undefBit.1 s.flags)).setRip
    (s.rip + 2#64)

theorem low_effect (s : Cpu) (live : s.ms = none) : X86.step ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩ s = lowResult s := by
  simp [lowResult,X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.getReg]

def gated (k : Rows) (s : Cpu) :=
  { (if k = Rows.cells then lowResult s else parseTested s) with
    rip := s.rip + if s.regs.get .rax = 0 then (if k = Rows.cells then 8#64 else 9#64)
           else delta k }

theorem gate (k : Rows) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + delta k) = true)
    (value : s.regs.get .rax = 0 ∨ s.regs.get .rax = raw k) :
    execute (resultTest k) s = gated k s := by
  have condition : Cc.ne.eval (parseTested s).flags = !(s.regs.get .rax == 0#64) := by
    simp [parseTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
  cases k <;> simp (config := {decide := true}) only [ite_true,ite_false,resultTest,execute,List.foldl_cons,List.foldl_nil,parse_test _ live,low_effect _ live]
  case cells =>
    rw [step_jcc _ _ (by exact live) (fun _ => by simp only [lowResult,Cpu.setRip,BitVec.add_assoc];exact target)]
    rcases value with ok | bad <;> simp (config := {decide := true}) [*,gated,lowResult,Cc.eval,
      Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      raw,delta,BitVec.add_assoc]
  all_goals
    rw [step_jcc _ _ (by exact live) (fun _ => by simp only [parseTested,BitVec.add_assoc];exact target)]
    rw [condition]
    simp only [gated,parseTested,BitVec.add_assoc]
    by_cases h : s.regs.get .rax = 0#64 <;> simp [h,delta]

theorem gate_log (k : Rows) (s : Cpu) (live : s.ms = none) :
    Native.eventsFor (resultTest k) s = record s.rip (resultTest k) [[],[]] := by
  cases k <;> simp (config := {decide := true}) only [ite_true,ite_false,resultTest,Native.eventsFor,record,parse_test _ live,low_effect _ live] <;> rfl

#print axioms gate
#print axioms gate_log
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
