import Proofs.SHA512Block.X86SeedWrapper
import Proofs.SHA512Block.X86SeedFinalReference

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.Reference.SHA512Block (hashSeed)

def wrapperStatusZero (s : Cpu) := step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ s

private theorem wrapperStatus_memory (s : Cpu) (live : s.ms = none) : (wrapperStatusZero s).mem = s.mem := by
  simp [wrapperStatusZero, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]

private theorem wrapperRestore_memory (s : Cpu) (before : s.ms = none) (live : (wrapperStatusZero s).ms = none)
    (link : canonical ((wrapperStatusZero s).mem.readSize .q ((wrapperStatusZero s).regs.get .rsp + 216#64 + 48#64)) = true) :
    (run wrapperRestore s).mem = s.mem := by
  let tail := wrapperStatusZero s
  have restore : run (returnCode 216#64 7) tail = restoredState tail 216#64 7 :=
    caller_leave_execution tail 216#64 7 live link
  have done : run wrapperRestore s = run (returnCode 216#64 7) tail := rfl
  exact (congrArg Cpu.mem (done.trans restore)).trans
    ((restored_stack_and_link tail 216#64 7).2.2.trans (wrapperStatus_memory s before))

structure SeedWrapperData (s : Cpu) (seed : Vector UInt8 32) : Prop where
  digest : SeedFinalData (wrapperFinalEntry s) seed
  target : (wrapperFinalEntry s).regs.get .rsi = s.regs.get .rsi
  finalLive : (wrapperFinalized s).ms = none
  zeroedLive : (wrapperStatusZero (wrapperFinalized s)).ms = none
  returnCanonical : canonical ((wrapperStatusZero (wrapperFinalized s)).mem.readSize .q
    ((wrapperStatusZero (wrapperFinalized s)).regs.get .rsp + 216#64 + 48#64)) = true

attribute [local irreducible] run finalReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedWrapper_reference (base : Val) (authority : Authority) (s : Cpu) (seed : Vector UInt8 32)
    (place : SeedWrapperPlacement base authority s) (data : SeedWrapperData s seed) (i : Fin 64) :
    (wrapperReturned s).mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec := by
  have stored : (wrapperReturned s).mem = (wrapperFinalized s).mem :=
    wrapperRestore_memory (wrapperFinalized s) data.finalLive data.zeroedLive data.returnCanonical
  rw [stored, ← data.target]
  exact seedFinal_reference (base + 400#64) authority (wrapperFinalEntry s) seed place.finalize data.digest i

end Crypto.SHA512Block.X86_64
