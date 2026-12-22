import Proofs.Secp256k1Verify.X86Route
import Proofs.Secp256k1Verify.Literal
namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open ECDH.X86_64 (parentTrace observes)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

open Sign (Separate32 stream32 stream32_eq Relocated relocate_words tagWords Stored store_limbs)

def storeOne : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 768)) (.imm 1),12⟩,
   ⟨.mov .q (.mem (fromReg .rsp 776)) (.imm 0),12⟩,
   ⟨.mov .q (.mem (fromReg .rsp 784)) (.imm 0),12⟩,
   ⟨.mov .q (.mem (fromReg .rsp 792)) (.imm 0),12⟩]


structure OneReady (s t : Cpu) : Prop where
  memory : (byteView t.mem) = putOne (byteView s.mem) (s.regs.get .rsp)
  pc : t.rip = s.rip + 48#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  regs : t.regs = s.regs

theorem one_effect (s : Cpu) (live : s.ms = none) :
    OneReady s (runOps storeOne s) := by
  simp only [storeOne,runOps,List.foldl_cons,List.foldl_nil]
  constructor
  all_goals simp (config := {decide := true}) [putOne,oneWord,writeWords,X86.step,Cpu.stopped,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Ea.addr,Ea.offset,fromReg,Cpu.writeMem,
    byteView_write64,BitVec.add_assoc,live]

theorem one_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace storeOne s = parentTrace storeOne t := by
  simp (config := {decide := true}) [storeOne,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,vs,vt,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.setRip,fromReg,
    Ea.addr,Ea.offset,sp,pc]

def loadLiteral (j : Literal) : List Instr :=
  let start : List Instr := match j with
    | .x => [⟨.lea .q .rdx {ripRel := true,disp := 0x16ab#64},7⟩]
    | .z => [⟨.lea .q .rdx {ripRel := true,disp := 0x1581#64},7⟩]
    | _ => []
  let src := if j = .square then GPR.r15 else GPR.rdx
  start ++
  [⟨.mov .q (.reg .rax) (.mem (fromReg src (j.delta + 0#64))),if j = .x then 3 else 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (j.slot + 0#64))) (.reg .rax),if j = .x then 5 else 8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg src (j.delta + 8#64))),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (j.slot + 8#64))) (.reg .rax),if j = .x then 5 else 8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg src (j.delta + 16#64))),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (j.slot + 16#64))) (.reg .rax),if j = .x then 5 else 8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg src (j.delta + 24#64))),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (j.slot + 24#64))) (.reg .rax),if j = .x then 5 else 8⟩]


def literalBase (s : Cpu) : Literal → BitVec 64
  | .square => s.regs.get .r15
  | .x => s.rip + 0x16b2#64
  | .y => s.regs.get .rdx
  | .z => s.rip + 0x1588#64

def literalSize : Literal → BitVec 64
  | .square => 48
  | .x => 42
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



theorem oneSlot_bytes : span 95 4 = storeOne := by decide +kernel

theorem oneSlot_checked :
    checkFragment 390 storeOne = true := by
  decide +kernel

theorem squareSlot_bytes : span 99 8 = loadLiteral .square := by decide +kernel

theorem squareSlot_checked :
    checkFragment 438 (loadLiteral .square) = true := by
  decide +kernel

theorem xSlot_bytes : span 107 9 = loadLiteral .x := by decide +kernel

theorem xSlot_checked :
    checkFragment 486 (loadLiteral .x) = true := by
  decide +kernel

theorem ySlot_bytes : span 116 8 = loadLiteral .y := by decide +kernel

theorem ySlot_checked :
    checkFragment 528 (loadLiteral .y) = true := by
  decide +kernel

theorem zSlot_bytes : span 124 9 = loadLiteral .z := by decide +kernel

theorem zSlot_checked :
    checkFragment 576 (loadLiteral .z) = true := by
  decide +kernel

end Crypto.Secp256k1.Verify.X86_64
