import Proofs.BlsFp2Sgn0.X86Code
import Proofs.BlsFp2Sgn0.Arithmetic
import Proofs.BlsFp2SignBit.X86StandardSelect

namespace Crypto.BlsFp2Sgn0.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord execute_append load_word_effect)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)

def startRead : List Instr :=
  [loadWord .r12 .rsp 0 4, ⟨.bin .and .d (.reg .r12) (.imm 1), 4⟩,
   ⟨.lea .q .rcx (fromReg .rsp), 4⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def scanCode := (List.replicate 6 foldWord).flatten
def testCode : List Instr := [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, setZero, widenZero]

theorem beforeSecond_split : beforeSecond = startRead ++ (scanCode ++ (testCode ++ arguments 48)) := by
  simp only [beforeSecond, startRead, scanCode, testCode, List.append_assoc]

structure ScanStart (s t : Cpu) : Prop where
  parity : t.regs.get .r12 = parityBit (readLimbs s.mem (s.regs.get .rsp))
  accumulator : t.regs.get .rax = 0#64
  cursor : t.regs.get .rcx = s.regs.get .rsp
  kept (reg : GPR) : reg ≠ .rax → reg ≠ .rcx → reg ≠ .r12 → t.regs.get reg = s.regs.get reg
  pc : t.rip = s.rip + 14#64
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxRecDepth 14000 in
theorem scan_start (s : Cpu) (live : s.ms = none) : ScanStart s (execute startRead s) := by
  let load := step (loadWord .r12 .rsp 0 4) s
  have loadDone := load_word_effect s .r12 .rsp 0 4 live
  have loadLive : load.ms = none := (congrArg Cpu.ms loadDone).trans live
  let mask := step ⟨.bin .and .d (.reg .r12) (.imm 1), 4⟩ load
  have maskDone := step_and_reg_op (s := load) (len := 4) .d .r12 false (.imm 1)
    (show Live load from loadLive) rfl
  have maskLive : mask.ms = none := (congrArg Cpu.ms maskDone).trans loadLive
  let place := step ⟨.lea .q .rcx (fromReg .rsp), 4⟩ mask
  have placeDone := Crypto.BlsFp2SignBit.X86_64.StandardCall.lea_from mask .rcx .rsp 0 4 maskLive
  change place = _ at placeDone
  have placeLive : place.ms = none := (congrArg Cpu.ms placeDone).trans maskLive
  have clear := step_xor_reg_reg (s := place) (len := 2) .d .rax .rax placeLive
  change ScanStart s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ place)
  rw [clear]
  rw [placeDone]
  dsimp only [mask]
  rw [maskDone]
  dsimp only [load]
  rw [loadDone]
  constructor <;>
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, readLimbs, parityBit, live,
      Cpu.getReg, Cpu.readOperand, Value.trunc, Value.writeView, BitVec.add_assoc]
  · bv_kernel
  · intro reg na nc np
    simp [Regs.get_set_ne, Ne.symm na, Ne.symm nc, Ne.symm np]

end Crypto.BlsFp2Sgn0.X86_64
