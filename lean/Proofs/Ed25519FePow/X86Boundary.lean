import Proofs.Ed25519FePow.X86Code
import Proofs.Ed25519FePow.X86Math
import Proofs.Ed25519PublicKey.X86CallerPowerInitWords
import Proofs.Ed25519PublicKey.X86CopyReturn

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.Ed25519.PublicKey.X86_64
  (ReadingCopy copiedPower encoderMov fieldAt powerAccumulator powerInit powerInit_value
    powerOutputCode powerRestore powerSave return_preserves_memory snapshotWords)
open Crypto.HMACSHA256.X86_64 (restored_status return_run)
open EthLib.Base.ByteOrder (ofLE)

private def powerArguments : List Instr := [encoderMov .rbx .rdx, encoderMov .r13 .rsi]

def powerSaved (s : Cpu) := run powerSave s
def powerSnapshotStart (s : Cpu) := run powerArguments (powerSaved s)
def powerSnapshot (s : Cpu) := run (snapshotWords .rdi 0 4) (powerSnapshotStart s)
def powerEntered (s : Cpu) := run powerSetup (powerSaved s)
def powerFinished (base : Val) (s : Cpu) := powerLoop base (powerEntered s) 255
def powerCopied (s : Cpu) := run powerOutputCode s
def powerStatus (s : Cpu) := step successStatus (powerCopied s)
def powerReturned (s : Cpu) := run powerRestore (powerStatus s)

private theorem run_append (a b : List Instr) (s : Cpu) :
    run (a ++ b) s = run b (run a s) := List.foldl_append

theorem setup_code (s : Cpu) : powerEntered s = run powerInit (powerSnapshot s) := by
  have code : powerSetup = powerArguments ++ snapshotWords .rdi 0 4 ++ powerInit := rfl
  simp only [powerEntered, code, run_append, powerSnapshot, powerSnapshotStart]

theorem setup_initial (s : Cpu) (live : (powerSnapshot s).ms = none) :
    ofLE (powerAccumulator (powerEntered s)) = 1 := by
  rw [setup_code]
  exact powerInit_value _ live

private theorem status_effect (s : Cpu) (live : s.ms = none) :
    let out := step successStatus s
    out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rax = 0#64 := by
  simp [successStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    show Value.trunc .d 0#64 = 0#64 from rfl, Regs.get_set_same]

theorem return_value (s : Cpu) (live : s.ms = none) (apart : ReadingCopy s 32 4)
    (copyLive : (powerCopied s).ms = none)
    (target : canonical ((powerStatus s).mem.readSize .q ((powerStatus s).regs.get .rsp + 72#64 + 48#64)) = true) :
    fieldAt (powerReturned s) (s.regs.get .rbx) = powerAccumulator s ∧ (powerReturned s).regs.get .rax = 0#64 := by
  have copy := copiedPower s live apart
  have status : (powerStatus s).mem = (powerCopied s).mem ∧ (powerStatus s).ms = none ∧
      (powerStatus s).regs.get .rax = 0#64 := status_effect (powerCopied s) copyLive
  have mem : (powerReturned s).mem = (powerCopied s).mem :=
    (return_preserves_memory (powerStatus s) 72#64 4 status.2.1 target).trans status.1
  have finish : (powerReturned s).regs.get .rax = (powerStatus s).regs.get .rax := by
    unfold powerReturned powerRestore
    rw [return_run (powerStatus s) 72#64 4 status.2.1 target]
    exact restored_status _ _ _
  exact ⟨by simpa only [powerCopied, fieldAt, powerAccumulator, Crypto.X25519.Add.X86_64.memoryWords, mem]
      using copy,
    finish.trans status.2.2⟩

end Crypto.Ed25519.FePow.X86_64
