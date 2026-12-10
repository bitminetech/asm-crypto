import Proofs.BlsG1Add.X86StandardSelectorEntry
import Proofs.BlsG1Add.X86StandardPredicates

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6400000

namespace Crypto.BlsG1Add.Standard.X86_64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.ModAdd.X86_64 (DataGrants dataAccesses data_grants_append)

def bankAddress : Ea := {ripRel := true, disp := -3968#64}

def poolAddress : Instr := ⟨.lea .q .rcx bankAddress,7⟩

theorem pool_address (s : Cpu) (live : s.ms = none) :
    step poolAddress s = {s with regs := s.regs.set .rcx (s.rip+7#64-3968#64), rip := s.rip+7#64} := by
  simp [poolAddress,bankAddress,step,Op.lockIllegal,Operand.locked,Cpu.stopped,live,Cpu.setReg,Cpu.setRip,
    Ea.addr,Ea.offset,Value.writeView_q,BitVec.sub_eq_add_neg]

def loadLimb (i : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx (BitVec.ofNat 64 (8 * i)))),if i = 0 then 3 else 4⟩

def storeLimb (dst : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem (fromReg dst off)) (.reg .rax),len⟩

def copyLimb (i : Nat) : List Instr :=
  [loadLimb i,storeLimb .r13 (BitVec.ofNat 64 (8 * i)) 4,storeLimb .r13 (BitVec.ofNat 64 (48+8*i)) 4]

def fillXY : Nat → List Instr
  | 0 => []
  | n+1 => fillXY n ++ copyLimb n

def clearEax : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
def clearEdi : Instr := ⟨.bin .xor .d (.reg .rdi) (.reg .rdi),2⟩
def zeroLimb : List Instr := [storeLimb .rcx 0#64 3,⟨.lea .q .rcx (fromReg .rcx 8#64),4⟩]

def fillZ : Nat → List Instr
  | 0 => []
  | n+1 => fillZ n ++ zeroLimb

def materialize : List Instr := [poolAddress] ++ fillXY 6 ++
  [⟨.lea .q .rcx (fromReg .r13 96#64),4⟩,clearEax] ++ fillZ 6 ++ [clearEdi,setImmediate .r14 18#64 6]

theorem materialize_code : checkSelector 417 materialize = true := by decide +kernel

def copyAddress (s : Cpu) (i : Nat) := s.regs.get .rcx+BitVec.ofNat 64 (8 * i)

theorem load_limb (s : Cpu) (i : Nat) (live : s.ms = none) :
    step (loadLimb i) s =
      {s with
        regs := s.regs.set .rax (s.mem.readSize .q (copyAddress s i))
        rip := s.rip+BitVec.ofNat 64 (if i = 0 then 3 else 4)} := by
  simp [loadLimb,copyAddress,fromReg,step,Op.lockIllegal,Operand.locked,Cpu.stopped,live,Cpu.setReg,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,wellFormed2,Operand.isMem,Ea.addr,Ea.offset,Value.writeView_q]

theorem store_limb (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step (storeLimb dst off len) s =
      {s with
        mem := s.mem.writeSize .q (s.regs.get dst+off) (s.regs.get .rax)
        rip := s.rip+BitVec.ofNat 64 len} := by
  simp [storeLimb,fromReg,step,Op.lockIllegal,Operand.locked,Cpu.stopped,live,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,wellFormed2,Operand.isMem,
    Ea.addr,Ea.offset,Value.writeView_q,Value.trunc_q]

def copiedMemory (s : Cpu) (i : Nat) :=
  let value := s.mem.readSize .q (copyAddress s i)
  let dst := s.regs.get .r13
  (s.mem.writeSize .q (dst+BitVec.ofNat 64 (8*i)) value).writeSize .q
    (dst+BitVec.ofNat 64 (48+8*i)) value

theorem copy_limb_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    execute (copyLimb i) s =
      {s with
        regs := s.regs.set .rax (s.mem.readSize .q (copyAddress s i))
        mem := copiedMemory s i
        rip := s.rip+BitVec.ofNat 64 (if i = 0 then 3 else 4)+8#64} := by
  simp only [copyLimb,execute,List.foldl_cons,List.foldl_nil]
  rw [load_limb _ _ live]
  rw [store_limb _ .r13 (BitVec.ofNat 64 (8*i)) 4 (by exact live)]
  rw [store_limb _ .r13 (BitVec.ofNat 64 (48+8*i)) 4 (by exact live)]
  simp [copiedMemory,Regs.get_set_ne,BitVec.add_assoc]

theorem zero_limb_effect (s : Cpu) (live : s.ms = none) :
    execute zeroLimb s =
      {s with
        regs := s.regs.set .rcx (s.regs.get .rcx+8#64)
        mem := s.mem.writeSize .q (s.regs.get .rcx) (s.regs.get .rax)
        rip := s.rip+7#64} := by
  simp only [zeroLimb,execute,List.foldl_cons,List.foldl_nil]
  rw [store_limb _ _ _ _ live,lea_reg _ _ _ _ _ (by exact live)]
  simp [BitVec.add_assoc]

end Crypto.BlsG1Add.Standard.X86_64
