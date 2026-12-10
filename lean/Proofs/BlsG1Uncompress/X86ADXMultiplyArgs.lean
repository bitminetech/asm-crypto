import Proofs.BlsG1Uncompress.X86ADXMultiplyCall

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)

def ADXMultiplySite.args : ADXMultiplySite → List Instr
  | .square => standardSquareArgs
  | .cube => standardCubeArgs

def ADXMultiplySite.argsOffset : ADXMultiplySite → Nat
  | .square => 0x198
  | .cube => 0x1ad

def ADXMultiplySite.argsLength : ADXMultiplySite → Val
  | .square => 16#64
  | .cube => 20#64

def ADXMultiplySite.leftOffset : ADXMultiplySite → Val
  | .square => 0#64
  | .cube => 144#64

def ADXMultiplySite.rightOffset : ADXMultiplySite → Val := fun _ => 0#64

def ADXMultiplySite.outputOffset : ADXMultiplySite → Val
  | .square => 144#64
  | .cube => 48#64

theorem adx_multiply_arguments_prepared (s : Cpu) (site : ADXMultiplySite) (live : s.ms = none) :
    ProductPrepared s (execute site.args s) site.leftOffset site.rightOffset site.outputOffset site.argsLength := by
  cases site with
  | square => exact standard_square_prepared s live
  | cube => exact standard_cube_prepared s live

def adxMultiplyEntryState (site : ADXMultiplySite) (s : Cpu) : Cpu :=
  step site.call (execute site.args s)

/-- Registers and link write on the two actual multiplication calls. -/
theorem adx_multiply_entry_effect {base : Val} (s : Cpu) (site : ADXMultiplySite)
    (pc : s.rip = base + BitVec.ofNat 64 site.argsOffset) (live : s.ms = none)
    (target : canonical (adxMultiplyAt base) = true) :
    (adxMultiplyEntryState site s).rip = adxMultiplyAt base ∧
    (adxMultiplyEntryState site s).regs.get .rdi = s.regs.get .rsp + site.leftOffset ∧
    (adxMultiplyEntryState site s).regs.get .rsi = s.regs.get .rsp + site.rightOffset ∧
    (adxMultiplyEntryState site s).regs.get .rdx = s.regs.get .rsp + site.outputOffset ∧
    (adxMultiplyEntryState site s).regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (adxMultiplyEntryState site s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64)
      (base + BitVec.ofNat 64 (site.offset + 5)) ∧ (adxMultiplyEntryState site s).ms = none := by
  let ready := execute site.args s
  have prepared := adx_multiply_arguments_prepared s site live
  change ProductPrepared s ready _ _ _ _ at prepared
  have atpc : ready.rip = base + BitVec.ofNat 64 site.offset := by
    rw [prepared.pc, pc, BitVec.add_assoc]
    cases site <;> rfl
  have call := adx_multiply_call_effect ready site atpc prepared.live target
  change step site.call ready = _ at call
  simp only [adxMultiplyEntryState]
  change (step site.call ready).rip = _ ∧ _
  rw [call]
  simp (config := {decide := true}) [Regs.get_set_ne, prepared.left, prepared.right, prepared.output,
    prepared.stack, prepared.memory, prepared.live]

end Crypto.BlsG1Uncompress.X86_64
