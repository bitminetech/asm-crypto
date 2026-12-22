import Proofs.Secp256k1Sign.MacHeader
import Proofs.Secp256k1Sign.X86MacCopy
import Proofs.Secp256k1Sign.X86Blocks

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open ECDH.X86_64 (parentTrace observes)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

def setupMac (kind : HeaderKind) : List Instr :=
  (if kind = .update then
    [⟨.mov .b (.mem (fromReg .rsp 120)) (.reg .rbx),4⟩,⟨.mov .q (.mem (fromReg .rsp 80)) (.reg .rdx),5⟩]
   else [⟨.mov .q (.mem (fromReg .rsp 80)) (.imm (if kind = .initial then 97 else 32)),9⟩]) ++
  [⟨.mov .q (.mem (fromReg .rsp 192)) (.imm 200),12⟩,
   ⟨.lea .q .rdi (fromReg .rsp 0),4⟩,⟨.lea .q .rsi (fromReg .rsp 64),5⟩,
   ⟨.lea .q .rdx (fromReg .rsp 192),8⟩,⟨.lea .q .rcx (fromReg .rsp 392),8⟩]

def macKind (j : MacIndex) : HeaderKind :=
  if j.val = 0 then .initial else if j.val = 2 then .update else .value

def setupIndex (j : MacIndex) : Nat := [137,153,174,191,209][j.val]'(by exact j.isLt)

def setupOffset (j : MacIndex) := site (macSite j) - 46

theorem setup_mac_bytes (os) : ∀ j : MacIndex,
    span os (setupIndex j) (setupMac (macKind j)).length = setupMac (macKind j) ∧
    (setupOffset j,setupIndex j,(setupMac (macKind j)).length) ∈ blocks ∧
    setupOffset j + 46 = site (macSite j) := by
  cases os <;> decide +kernel

structure MacPrepared (kind : HeaderKind) (s t : Cpu) : Prop where
  memory : (byteView t.mem) = prepareMac kind (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbx) (s.regs.get .rdx)
  pc : t.rip = s.rip + 46#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  key : t.regs.get .rdi = s.regs.get .rsp
  message : t.regs.get .rsi = s.regs.get .rsp + 64#64
  scratch : t.regs.get .rdx = s.regs.get .rsp + 192#64
  output : t.regs.get .rcx = s.regs.get .rsp + 392#64
  live : t.ms = none
  saved : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem setup_mac_effect (kind : HeaderKind) (s : Cpu) (live : s.ms = none) :
    MacPrepared kind s (runOps (setupMac kind) s) := by
  cases kind <;> simp (config := {decide := true}) [setupMac,
    List.cons_append,List.nil_append,runOps,List.foldl_cons,List.foldl_nil]
  all_goals constructor
  all_goals try intro r a b c d
  all_goals simp (config := {decide := true}) [prepareMac,HeaderKind.lengthWord,X86.step,Cpu.stopped,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,Regs.get_set_same,
    Ea.addr,Ea.offset,fromReg,Cpu.writeMem,byteView_write64,BitVec.add_assoc, *]
  all_goals try simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  simp [Mem.writeSize,Mem.writeN,Value.trunc,Size.bytes,Size.mask,Crypto.X86_64.byteView_write]
  congr 3
  exact BitVec.and_allOnes

end Crypto.Secp256k1.Sign.X86_64
