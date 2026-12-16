import Proofs.KzgFft.X86Operations
import Proofs.KzgFft.Index
import Proofs.KzgBitReversal.X86Address
import Proofs.Poly1305.X86MacFragments
import Proofs.KzgBatchInverse.X86Step

namespace Crypto.Kzg.Fft.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand execute_append)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

private theorem count_eq (s : Cpu) : Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) =
    (s.regs.get .rcx).toNat % 64 := by
  rw [show s.getReg .b .rcx = s.regs.get .rcx &&& 255#64 by rfl]
  simp only [Flags.shiftCount, BitVec.toNat_setWidth, BitVec.toNat_and]
  change (((s.regs.get .rcx).toNat &&& 255) % 256) % 64 = _
  rw [show (s.regs.get .rcx).toNat &&& 255 = (s.regs.get .rcx).toNat % 256 from
    Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256)]


theorem shift_effect (s : Cpu) (k : ShiftKind) (r : GPR) (live : s.ms = none) :
    let out := step ⟨.shift k .q (.reg r) .cl,3⟩ s
    let d := (s.regs.get .rcx).toNat % 64
    let v := s.regs.get r
    let val := match k with
      | .shl => v <<< d
      | .shr => v >>> d
      | .sar => Value.sar .q v d
    out = {s with regs := s.regs.set r val, rip := s.rip + 3#64, flags := out.flags, oracle := out.oracle} := by
  cases k <;> simp only [step,Cpu.stopped,live,Op.lockIllegal,Bool.false_eq_true,if_false,
    Option.isSome_none,count_eq] <;>
    by_cases zero : (s.regs.get .rcx).toNat % 64 = 0 <;>
    simp [zero,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.undefBit,
      Cpu.setFlags,Value.trunc_q,Value.writeView_q]

theorem inc_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .d (.reg .rcx) (.imm 1#64),3⟩ s =
    let a := s.getReg .d .rcx
    ((s.setFlags (Flags.add .d a 1#64 s.flags)).setReg .d .rcx
      (Flags.addResult .d a 1#64)).setRip (s.rip + 3#64) := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.writeOperand,
    wellFormed2,Operand.isMem]
  rfl

def counter (s : Cpu) := s.regs.get .rsp + 32#64
def index (s : Cpu) := s.mem.readSize .q (counter s)

def locate := indicesOps.take 12
def storePair := indicesOps.drop 12

def Located (s t : Cpu) (lo hi offset : Val) : Prop :=
  t.rip = s.rip + 43#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
  t.regs.get .r9 = lo ∧ t.regs.get .r11 = hi ∧ t.regs.get .r10 = offset ∧
  t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15

theorem locate_effect (s : Cpu) (live : s.ms = none) :
    let d := (s.regs.get .r14).toNat % 64
    let h := 1#64 <<< d
    let offset := index s &&& (h - 1#64)
    let l := ((index s >>> d) <<< ((d+1)%64)) + offset
    Located s (execute locate s) l (l+h) offset := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [locate,indicesOps,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl,step_mov_reg_reg .q .rcx .r14 (by exact live),
    step_mov_reg_reg .q .r9 .rax (by exact live),shift_effect _ .shr .r9 (by exact live),
    step_mov_reg_imm _ _ _ (by exact live),shift_effect _ .shl .r8 (by exact live),
    step_lea .q .r10 _ (by exact live) rfl,step_and_reg_reg _ _ _ (by exact live),
    inc_step _ (by exact live),shift_effect _ .shl .r9 (by exact live),
    step_add_reg_reg _ _ _ (by exact live),step_lea _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [Located,index,counter,Cpu.getReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Flags.shiftCount,Flags.addResult,Value.writeView,Value.trunc,Size.mask,full,live,
    BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]

  have count (x : Nat) :
      ((((x &&& 4294967295) + 1) % 18446744073709551616 &&& 4294967295 &&& 4294967295) % 64)
      = (x+1) % 64 := by
    have m (y : Nat) : y &&& 4294967295 = y % 4294967296 := Nat.and_two_pow_sub_one_eq_mod y 32
    simp only [m, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 4294967296),
      Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 18446744073709551616)]
    omega
  simp only [count,BitVec.sub_eq_add_neg,BitVec.and_comm]
  repeat' constructor

end Crypto.Kzg.Fft.X86_64
