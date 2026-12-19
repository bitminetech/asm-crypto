import Proofs.Secp256k1Sign.Literal
import Proofs.Secp256k1Sign.X86Blocks

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open ECDH.X86_64 (parentTrace observes)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

def loadLiteral (j : Literal) : List Instr :=
  let start : List Instr := match j with
    | .x => [⟨.lea .q .rdx {ripRel := true,disp := 0x1fd4#64},7⟩]
    | .z => [⟨.lea .q .rdx {ripRel := true,disp := 0x1e9e#64},7⟩]
    | _ => []
  let src := if j = .square then GPR.r15 else GPR.rdx
  start ++
  [⟨.mov .q (.reg .rax) (.mem (fromReg src (j.delta + 0#64))),if j = .x then 3 else 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (j.slot + 0#64))) (.reg .rax),8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg src (j.delta + 8#64))),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (j.slot + 8#64))) (.reg .rax),8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg src (j.delta + 16#64))),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (j.slot + 16#64))) (.reg .rax),8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg src (j.delta + 24#64))),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (j.slot + 24#64))) (.reg .rax),8⟩]

theorem literal_bytes (os) :
    span os 88 8 = loadLiteral .square ∧
    span os 96 9 = loadLiteral .x ∧
    span os 105 8 = loadLiteral .y ∧
    span os 113 9 = loadLiteral .z := by
  cases os <;> decide +kernel

def literalBase (s : Cpu) : Literal → BitVec 64
  | .square => s.regs.get .r15
  | .x => s.rip + 0x1fdb#64
  | .y => s.regs.get .rdx
  | .z => s.rip + 0x1ea5#64

def literalSize : Literal → BitVec 64
  | .square => 48
  | .x => 54
  | .y => 48
  | .z => 55

def literalPtr (s : Cpu) (j : Literal) := literalBase s j + j.delta

structure LiteralLoaded (j : Literal) (s t : Cpu) : Prop where
  memory : (byteView t.mem) = stream32 (byteView s.mem) (literalPtr s j) (s.regs.get .rsp + j.slot) 4
  pc : t.rip = s.rip + literalSize j
  stack : t.regs.get .rsp = s.regs.get .rsp
  next : j = .x → t.regs.get .rdx = literalBase s j
  live : t.ms = none
  saved : ∀ i, i ≠ .rax → i ≠ .rdx → t.regs.get i = s.regs.get i

theorem literal_effect (j : Literal) (s : Cpu) (live : s.ms = none) :
    LiteralLoaded j s (runOps (loadLiteral j) s) := by
  cases j <;> simp (config := {decide := true}) [loadLiteral,runOps,List.foldl_cons,List.foldl_nil]
  all_goals constructor
  all_goals try
    intro i a b
    have na := Ne.symm a
    have nb := Ne.symm b
  all_goals simp (config := {decide := true}) [literalPtr,literalBase,literalSize,Literal.delta,Literal.src,Literal.slot,Literal.dst,X86.step,Cpu.stopped,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
    Regs.get_set_ne,Regs.get_set_same,Regs.set_set_same,Ea.addr,Ea.offset,
    fromReg,Cpu.readMem,Cpu.writeMem,stream32,byteView_write64,byteView_read64,BitVec.add_assoc, *]

theorem LiteralLoaded.relocated {s t : Cpu} {j : Literal} (h : LiteralLoaded j s t)
    (apart : Separate32 (literalPtr s j) (s.regs.get .rsp + j.slot)) :
    Relocated (byteView s.mem) (byteView t.mem) (literalPtr s j) (s.regs.get .rsp + j.slot) := by
  rw [h.memory,stream32_eq _ _ _ apart _ (by decide)]
  exact relocate_words _ _ _

theorem literal_public (j : Literal) {s t : Cpu}
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pool : s.regs.get .r15 = t.regs.get .r15)
    (xy : j = .y → s.regs.get .rdx = t.regs.get .rdx) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace (loadLiteral j) s = parentTrace (loadLiteral j) t := by
  cases j <;> simp at xy <;> simp (config := {decide := true}) [loadLiteral,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,vs,vt,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,fromReg,
    Ea.addr,Ea.offset,Regs.get_set_ne,Regs.get_set_same,sp,pc,pool,xy]

end Crypto.Secp256k1.Sign.X86_64
