import Proofs.Secp256k1Sign.MacBuffer
import Proofs.Secp256k1Sign.RISCVBlocks

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

def saveTag (key : Bool) : List Op :=
  let d : Addr := if key then 24 else 88
  [scalar (.load .double 5 2 392) 2,scalar (.store .double 5 2 (d + 0#64)) 2,
   scalar (.load .double 5 2 400) 2,scalar (.store .double 5 2 (d + 8#64)) 2,
   scalar (.load .double 5 2 408) 2,scalar (.store .double 5 2 (d + 16#64)) 2,
   scalar (.load .double 5 2 416) 2,scalar (.store .double 5 2 (d + 24#64)) 2]

abbrev MacIndex := Fin 3

def macSite (j : MacIndex) : Fin 14 := ⟨j.val,by omega⟩

def replacesKey (j : MacIndex) := decide (j.val = 0)

def saveIndex (j : MacIndex) : Nat := [411,428,461][j.val]'(by exact j.isLt)

def returnOffset (j : MacIndex) := site (macSite j) + 4

theorem save_tag_bytes : ∀ j : MacIndex,
    span (saveIndex j) 8 = saveTag (replacesKey j) ∧
    (returnOffset j,saveIndex j,8) ∈ blocks ∧
    operation (macSite j) = .mac := by
  decide +kernel

structure TagSaved (key : Bool) (s t : CPU) : Prop where
  memory : t.mem = copyTag s.mem (s.reg 2) key
  pc : t.pc = s.pc + 16#64
  stack : t.reg 2 = s.reg 2
  saved : ∀ r : Reg, r ≠ 5#5 → t.reg r = s.reg r

theorem save_tag_effect (key : Bool) (s : CPU) :
    TagSaved key s (runOps (saveTag key) s) := by
  have tag : copyTag s.mem (s.reg 2) key = streamTag s.mem (s.reg 2) key 4 := (stream_eq _ _ _ _ (by decide)).symm
  change copyTag s.mem s.regs[2] key = streamTag s.mem s.regs[2] key 4 at tag
  constructor
  all_goals try
    intro r h
    have ne : 5 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [saveTag,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,CPU.write,Crypto.RISCV64.Width.store,
    Crypto.RISCV64.Width.load,streamTag, *]

end Crypto.Secp256k1.Sign.RISCV64
