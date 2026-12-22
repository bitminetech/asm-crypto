import Proofs.Secp256k1Verify.RISCVRoute
import Proofs.Secp256k1Verify.Literal
namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

open Sign (Separate32 stream32 stream32_eq Relocated relocate_words tagWords Stored store_limbs)

def storeOne : List Op :=
  [scalar (.addi 5 0 1) 2,scalar (.store .double 5 2 768) 4,
   scalar (.store .double 0 2 776) 4,scalar (.store .double 0 2 784) 4,scalar (.store .double 0 2 792) 4]


structure OneReady (s t : CPU) : Prop where
  memory : t.mem = putOne s.mem (s.reg 2)
  pc : t.pc = s.pc + 18#64
  stack : t.reg 2 = s.reg 2
  saved : ∀ r : Reg, r ≠ 5#5 → t.reg r = s.reg r

theorem one_effect (s : CPU) :
    OneReady s (runOps storeOne s) := by
  constructor
  all_goals try
    intro r ne
    have n5 : 5 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [storeOne,putOne,oneWord,writeWords,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,CPU.write,Crypto.RISCV64.Width.store, *]

theorem one_public {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) : observations storeOne s = observations storeOne t := by
  change s.regs[2] = t.regs[2] at sp
  simp [storeOne,observations,scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,CPU.put,pc,sp]

def loadLiteral (j : Literal) : List Op :=
  let start : List Op := match j with
    | .x => [scalar (.auipc 6 0x1000) 4,scalar (.addi 6 6 794) 4]
    | .z => [scalar (.auipc 6 0x1000) 4,scalar (.addi 6 6 530) 4]
    | _ => []
  let src : Reg := if j = .square then 25 else 6
  start ++
  [scalar (.load .double 5 src (j.delta + 0#64)) 4,
   scalar (.store .double 5 2 (j.slot + 0#64)) (if j = .square then 4 else 2),
   scalar (.load .double 5 src (j.delta + 8#64)) 4,
   scalar (.store .double 5 2 (j.slot + 8#64)) (if j = .square then 4 else 2),
   scalar (.load .double 5 src (j.delta + 16#64)) 4,
   scalar (.store .double 5 2 (j.slot + 16#64)) (if j = .square then 4 else 2),
   scalar (.load .double 5 src (j.delta + 24#64)) 4,
   scalar (.store .double 5 2 (j.slot + 24#64)) (if j = .square then 4 else 2)]


def literalBase (s : CPU) : Literal → BitVec 64
  | .square => s.reg 25
  | .x => s.pc + 4890#64
  | .y => s.reg 6
  | .z => s.pc + 4626#64

def literalSize : Literal → BitVec 64
  | .square => 32
  | .x => 32
  | .y => 24
  | .z => 32

def literalPtr (s : CPU) (j : Literal) := literalBase s j + j.delta

structure LiteralLoaded (j : Literal) (s t : CPU) : Prop where
  memory : t.mem = stream32 s.mem (literalPtr s j) (s.reg 2 + j.slot) 4
  pc : t.pc = s.pc + literalSize j
  stack : t.reg 2 = s.reg 2
  next : j = .x → t.reg 6 = literalBase s j
  saved : ∀ i : Reg, 9#5 ≤ i → t.reg i = s.reg i

theorem literal_effect (j : Literal) (s : CPU) :
    LiteralLoaded j s (runOps (loadLiteral j) s) := by
  cases j <;> constructor
  all_goals try
    intro i hi
    have n5 : 5 ≠ i.toNat := by bv_omega
    have n6 : 6 ≠ i.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [literalPtr,literalBase,literalSize,Literal.delta,Literal.src,Literal.slot,Literal.dst,loadLiteral,stream32,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,CPU.write,Crypto.RISCV64.Width.store,Crypto.RISCV64.Width.load, *]

theorem LiteralLoaded.relocated {s t : CPU} {j : Literal} (h : LiteralLoaded j s t)
    (apart : Separate32 (literalPtr s j) (s.reg 2 + j.slot)) :
    Relocated s.mem t.mem (literalPtr s j) (s.reg 2 + j.slot) := by
  rw [h.memory,stream32_eq _ _ _ apart _ (by decide)]
  exact relocate_words _ _ _

theorem literal_public (j : Literal) {s t : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (pool : s.reg 25 = t.reg 25)
    (xy : j = .y → s.reg 6 = t.reg 6) :
    observations (loadLiteral j) s = observations (loadLiteral j) t := by
  change s.regs[2] = t.regs[2] at sp
  change s.regs[25] = t.regs[25] at pool
  change j = .y → s.regs[6] = t.regs[6] at xy
  cases j <;> simp at xy <;> simp (config := {decide := true}) [loadLiteral,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,CPU.put,
    pc,sp,pool,xy]



theorem oneSlot_bytes : span 381 5 = storeOne := by decide +kernel

theorem oneSlot_checked (base : BitVec 64) :
    checkFragment (program base) () 1340 storeOne = true := by
  change checkFragment (program 0) () 1340 storeOne = true
  decide +kernel

theorem squareSlot_bytes : span 386 8 = loadLiteral .square := by decide +kernel

theorem squareSlot_checked (base : BitVec 64) :
    checkFragment (program base) () 1358 (loadLiteral .square) = true := by
  change checkFragment (program 0) () 1358 (loadLiteral .square) = true
  decide +kernel

theorem xSlot_bytes : span 394 10 = loadLiteral .x := by decide +kernel

theorem xSlot_checked (base : BitVec 64) :
    checkFragment (program base) () 1390 (loadLiteral .x) = true := by
  change checkFragment (program 0) () 1390 (loadLiteral .x) = true
  decide +kernel

theorem ySlot_bytes : span 404 8 = loadLiteral .y := by decide +kernel

theorem ySlot_checked (base : BitVec 64) :
    checkFragment (program base) () 1422 (loadLiteral .y) = true := by
  change checkFragment (program 0) () 1422 (loadLiteral .y) = true
  decide +kernel

theorem zSlot_bytes : span 412 10 = loadLiteral .z := by decide +kernel

theorem zSlot_checked (base : BitVec 64) :
    checkFragment (program base) () 1446 (loadLiteral .z) = true := by
  change checkFragment (program 0) () 1446 (loadLiteral .z) = true
  decide +kernel

end Crypto.Secp256k1.Verify.RISCV64
