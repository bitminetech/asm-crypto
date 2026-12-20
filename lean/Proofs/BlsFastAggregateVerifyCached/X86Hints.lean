import Proofs.BlsFastAggregateVerifyCached.X86AheadReplay
import Proofs.KzgFrMul.X86SignedLow

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8500000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.Keccak256 (byteLength)

def mulStride (d : GPR) : Instr := ⟨.imulr .q d (.mem (fromReg .r12 8)) none,6⟩
def mulSlot (d r : GPR) : Instr := ⟨.imulr .q d (.reg r) (some 152),7⟩
def hint (off : Val) (n : Nat) : Instr := ⟨.prefetch .t0 (fromReg .rdx off),n⟩

def hintCode : List Instr :=
  [⟨.mov .q (.reg .rdx) (.reg .rcx),3⟩,mulStride .rdx,
   ⟨.bin .add .q (.reg .rdx) (.reg .rbx),3⟩,hint 0 3,hint 40 4,mulSlot .rdx .rcx,
   ⟨.bin .add .q (.reg .rdx) (.mem (fromReg .r12 16)),5⟩,
   ⟨.bin .add .q (.reg .rdx) (.reg .r12),3⟩,hint 0 3,hint 64 4,hint 128 7,hint 144 7]

def addresses : List Instr :=
  [⟨.mov .q (.reg .r14) (.reg .rax),3⟩,mulStride .r14,
   ⟨.bin .add .q (.reg .r14) (.reg .rbx),3⟩,mulSlot .r15 .rax,
   ⟨.bin .add .q (.reg .r15) (.mem (fromReg .r12 16)),5⟩,
   ⟨.bin .add .q (.reg .r15) (.reg .r12),3⟩]

def checkedAt (fast : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | n, op :: rest =>
    decide (decodeAt decodeChunk (bytes fast) n = some op ∧ n + op.len ≤ byteLength (bytes fast) ∧ n < 2^64) &&
      checkedAt fast (n+op.len) rest

theorem hints_checked (fast : Bool) : checkedAt fast 318 hintCode = true := by
  cases fast <;> decide +kernel

theorem addresses_checked (fast : Bool) : checkedAt fast 373 addresses = true := by
  cases fast <;> decide +kernel

def product (s : Cpu) (d : GPR) (a b len : Val) : Cpu :=
  let (sf, t) := s.undefBit
  let (zf, t) := t.undefBit
  let (af, t) := t.undefBit
  let (pf, t) := t.undefBit
  {t with flags := Flags.mulFlags (Value.imulOverflow .q a b) sf zf af pf s.flags,
          regs := s.regs.set d (a*b), rip := s.rip + len}

theorem stride_effect (s : Cpu) (d : GPR) (live : s.ms = none) :
    step (mulStride d) s =
      product s d (s.regs.get d) (s.mem.readSize .q (s.regs.get .r12+8)) 6 := by
  simp (config := {decide := true}) [mulStride,product,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.readOperand,Cpu.readMem,Cpu.getReg,fromReg,Ea.addr,Ea.offset,
    imul_low,Cpu.undefBit,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Value.writeView_q]

theorem slot_effect (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step (mulSlot d r) s = product s d (s.regs.get r) 152 7 := by
  simp (config := {decide := true}) [mulSlot,product,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.readOperand,Cpu.getReg,Value.trunc_q,imul_low,Cpu.undefBit,
    Cpu.setReg,Cpu.setRip,Cpu.setFlags,Value.writeView_q]

theorem hint_effect (s : Cpu) (off : Val) (n : Nat) (live : s.ms = none) :
    step (hint off n) s = {s with rip := s.rip + BitVec.ofNat 64 n} := by
  simp [hint,fromReg,step,Cpu.stopped,live,Op.lockIllegal,Cpu.setRip]

#print axioms hints_checked
#print axioms addresses_checked
#print axioms stride_effect
#print axioms slot_effect
#print axioms hint_effect

end Crypto.BlsFastAggregateVerifyCached.X86_64
