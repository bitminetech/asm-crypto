import Proofs.Secp256k1Sign.Literal
import Proofs.Secp256k1Sign.RISCVBlocks

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

def loadLiteral (j : Literal) : List Op :=
  let start : List Op := match j with
    | .x => [scalar (.auipc 6 0x2000) 4,scalar (.addi 6 6 64) 4]
    | .z => [scalar (.auipc 6 0x2000) 4,scalar (.addi 6 6 (-216#64)) 4]
    | _ => []
  let src : Reg := if j = .square then 25 else 6
  start ++
  [scalar (.load .double 5 src (j.delta + 0#64)) 4,
   scalar (.store .double 5 2 (j.slot + 0#64)) 4,
   scalar (.load .double 5 src (j.delta + 8#64)) 4,
   scalar (.store .double 5 2 (j.slot + 8#64)) 4,
   scalar (.load .double 5 src (j.delta + 16#64)) 4,
   scalar (.store .double 5 2 (j.slot + 16#64)) 4,
   scalar (.load .double 5 src (j.delta + 24#64)) 4,
   scalar (.store .double 5 2 (j.slot + 24#64)) 4]

theorem literal_bytes :
    span 338 8 = loadLiteral .square ∧
    span 346 10 = loadLiteral .x ∧
    span 356 8 = loadLiteral .y ∧
    span 364 10 = loadLiteral .z := by
  decide +kernel

def literalBase (s : CPU) : Literal → BitVec 64
  | .square => s.reg 25
  | .x => s.pc + 0x2040#64
  | .y => s.reg 6
  | .z => s.pc + 0x1f28#64

def literalSize : Literal → BitVec 64
  | .square => 32
  | .x => 40
  | .y => 32
  | .z => 40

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

end Crypto.Secp256k1.Sign.RISCV64
