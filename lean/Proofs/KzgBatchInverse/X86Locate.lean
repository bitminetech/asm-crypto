import Proofs.KzgBatchInverse.X86Capture
namespace Crypto.Kzg.BatchInverse.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000


open Crypto.Poly1305.X86_64 (move move_effect)
def addresses : List Instr := [move .r14 .r13,⟨.shift .shl .q (.reg .r14) (.imm8 5#8),4⟩,
  ⟨.lea .q .r15 {base := some .rbx, index := some .r14},4⟩,
  ⟨.bin .add .q (.reg .r14) (.reg .rbp),3⟩]
def retreat : List Instr := [⟨.bin .sub .q (.reg .r13) (.imm 1#64),4⟩]
def savePrefix := span false 27 8
def testForward := span false 35 5
def testBack := span false 64 5

theorem locate_bytes : forwardBody = addresses ++ savePrefix ++ testForward ∧
    lookup = retreat ++ addresses ++ testBack := by decide +kernel

theorem retreat_effect (s : Cpu) (live : s.ms = none) :
    let t := execute retreat s
    t.regs = s.regs.set .r13 (s.regs.get .r13 - 1#64) ∧ t.rip = s.rip + 4#64 ∧
      t.mem = s.mem ∧ t.ms = none := by
  simp only [retreat,execute,List.foldl_cons,List.foldl_nil]
  rw [step_sub_reg_imm _ _ _ live]
  simp (config := {decide := true}) [Flags.subResult,Cpu.getReg,Value.writeView_q,live]

structure Located (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 14#64
  memory : t.mem = s.mem
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  source : t.regs.get .rbp = s.regs.get .rbp
  dest : t.regs.get .rbx = s.regs.get .rbx
  count : t.regs.get .r12 = s.regs.get .r12
  index : t.regs.get .r13 = s.regs.get .r13
  input : t.regs.get .r14 = (s.regs.get .r13 <<< 5) + s.regs.get .rbp
  output : t.regs.get .r15 = s.regs.get .rbx + (s.regs.get .r13 <<< 5)

theorem address_effect (s : Cpu) (live : s.ms = none) : Located s (execute addresses s) := by
  simp only [addresses,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ _ _ live,step_shift_reg_nonzero .shl .q .r14 _ (by exact live) (by decide),
    step_lea _ _ _ (by exact live) rfl, step_add_reg_reg .q .r14 .rbp (by exact live)]
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  constructor <;> simp (config := {decide := true}) [Cpu.getReg, Flags.shiftCount, Flags.addResult,
    Value.writeView, Value.trunc, Size.mask,fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal]

end Crypto.Kzg.BatchInverse.X86_64
