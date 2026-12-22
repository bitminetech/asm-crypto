import Proofs.Secp256k1Sign.MacBuffer
import Proofs.Secp256k1Sign.X86Blocks

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open ECDH.X86_64 (parentTrace observes)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

def saveTag (key : Bool) : List Instr :=
  let d : Val := if key then 24 else 88
  [⟨.lea .q .rdx (fromReg .rsp 392),8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rdx 0)),3⟩,
   ⟨.mov .q (.mem (fromReg .rsp (d + 0#64))) (.reg .rax),5⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rdx 8)),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (d + 8#64))) (.reg .rax),5⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rdx 16)),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (d + 16#64))) (.reg .rax),5⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rdx 24)),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (d + 24#64))) (.reg .rax),5⟩]

abbrev MacIndex := Fin 5

def macSite (j : MacIndex) : Fin 16 := ⟨j.val,by omega⟩

def replacesKey (j : MacIndex) := decide (j.val = 0 ∨ j.val = 2)

def saveIndex (j : MacIndex) : Nat := [144,160,182,198,216][j.val]'(by exact j.isLt)

def returnOffset (j : MacIndex) := site (macSite j) + 5

theorem save_tag_bytes (os) : ∀ j : MacIndex,
    span os (saveIndex j) 9 = saveTag (replacesKey j) ∧
    (returnOffset j,saveIndex j,9) ∈ blocks ∧
    armX86Operation (macSite j) = .mac := by
  cases os <;> decide +kernel

structure TagSaved (key : Bool) (s t : Cpu) : Prop where
  memory : (byteView t.mem) = copyTag (byteView s.mem) (s.regs.get .rsp) key
  pc : t.rip = s.rip + 43#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → r ≠ .rdx → t.regs.get r = s.regs.get r

theorem save_tag_effect (key : Bool) (s : Cpu) (live : s.ms = none) :
    TagSaved key s (runOps (saveTag key) s) := by
  have tag : copyTag (byteView s.mem) (s.regs.get .rsp) key = streamTag (byteView s.mem) (s.regs.get .rsp) key 4 :=
    (stream_eq _ _ _ _ (by decide)).symm
  simp only [saveTag,runOps,List.foldl_cons,List.foldl_nil]
  constructor
  all_goals try
    intro r a b
    have na := Ne.symm a
    have nb := Ne.symm b
  all_goals simp (config := {decide := true}) [X86.step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,Regs.get_set_same,Regs.set_set_same,Ea.addr,Ea.offset,
    fromReg,Cpu.readMem,Cpu.writeMem,streamTag,byteView_write64,byteView_read64,BitVec.add_assoc, *]

end Crypto.Secp256k1.Sign.X86_64
