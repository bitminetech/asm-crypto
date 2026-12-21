import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchContents

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

open Crypto.RISCV64 (Access Instruction Width)
open Crypto.AES128CTR.RISCV64 (DataGrants Op)
open Crypto.ARM64.Imported (canWrite_write64 canRead_write64)

def R (m : Arm64.Memory) (a : BitVec 64) := (Access.read a .double).permitted m = true
def W (m : Arm64.Memory) (a : BitVec 64) := (Access.write a .double).permitted m = true

variable {m : Arm64.Memory} {p : BitVec 64}

theorem R.after (h : R m p) (a v : BitVec 64) : R (m.write64 a v) p := by
  simp only [R,Access.permitted,Bool.and_eq_true] at *
  exact ⟨h.1,canRead_write64 _ _ _ _ _ h.2⟩

@[simp] theorem W.after (a v : BitVec 64) : W (m.write64 a v) p ↔ W m p := by
  simp only [W,Access.permitted,canWrite_write64]

namespace Block

def Rights (s : CPU) : Part → Prop
  | .reset => W s.mem (addr s)
  | .test => R s.mem (addr s) ∧ R s.mem (s.reg 2 + 88#64)
  | .fetch => R s.mem (s.reg 2) ∧ R s.mem (slot s)
  | .advance => R s.mem (addr s) ∧ W s.mem (addr s)
  | .insert => R s.mem (s.reg 2) ∧ W s.mem (slot s) ∧ W s.mem (s.reg 2 + 88#64)
  | .publish => R s.mem (addr s) ∧ R s.mem (s.reg 2 + 8#64) ∧ W s.mem (destination s)

theorem rights (c : Context) (s : CPU) (p : Part) :
    Grants c p s ↔ Rights s p := by
  cases p <;> simp (config := {decide := true}) [Grants,DataGrants,ops,Rights,R,W,load,
    addr,slot,cursor,destination,row,Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,CPU.write,Width.store,
    Access.permitted,canWrite_write64]

#print axioms rights
end Block
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
