import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVMetadata
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pointers

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 hiding run
open Crypto.Kzg.FrInverse.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

private theorem product (i : Nat) :
    BitVec.ofNat 64 (i % 18446744073709551616 * 48) = BitVec.ofNat 64 i * 48#64 := by
  have eq : BitVec.ofNat 64 (i % 18446744073709551616) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,show 2^64 = 18446744073709551616 by decide,Nat.mod_mod]
  rw [BitVec.ofNat_mul,eq]

structure PointSetup (s u : CPU) (b : Buffers) (item : ListBuffer) (i len : Nat)
    (memory : Arm64.Memory) : Prop where
  pc : u.pc = s.pc + BitVec.ofNat 64 len
  stack : u.reg 2#5 = s.reg 2#5
  input : u.reg 10#5 = (item.item 48 i).base
  point : u.reg 11#5 = b.point.base
  written : u.mem = memory
  saved0 : u.reg 9#5 = s.reg 9#5
  saved1 : u.reg 18#5 = s.reg 18#5
  saved2 : u.reg 19#5 = s.reg 19#5
  saved3 : u.reg 20#5 = s.reg 20#5
  saved4 : u.reg 21#5 = s.reg 21#5
  saved5 : u.reg 22#5 = s.reg 22#5
  saved6 : u.reg 23#5 = s.reg 23#5
  saved7 : u.reg 24#5 = s.reg 24#5
  saved8 : u.reg 25#5 = s.reg 25#5
  saved9 : u.reg 26#5 = s.reg 26#5

theorem commitArgs_effect (s : CPU) (b : Buffers) (q : Request) (i : Nat)
    (ptr : s.reg 9#5 = b.commitments.data)
    (place : s.reg 22#5 = b.request.base)
    (cursor : s.reg 26#5 = BitVec.ofNat 64 i) :
    PointSetup s (run commitArgs s) b b.commitments i 32
      (b.insert q.m i s.mem) := by
  rw [commitArgs_bytes]
  have address : BitVec.ofNat 64 i * 48#64 + b.commitments.data = (b.commitments.item 48 i).base :=
    b.commitments.scaled i 48
  constructor <;> simp (config := {decide := true}) [commitArgsOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    reg_advance,reg_put,product,show s.reg 0#5 = 0 from reg_zero s,BitVec.add_assoc,ptr,place,cursor,address,b.point_base,
    Width.store,Buffers.insert,b.reverse_slot q.m i]

theorem proofArgs_effect (s : CPU) (b : Buffers) (i : Nat)
    (ptr : s.reg 21#5 = b.proofs.data)
    (place : s.reg 22#5 = b.request.base)
    (cursor : s.reg 26#5 = BitVec.ofNat 64 i) :
    PointSetup s (run proofArgs s) b b.proofs i 14
      s.mem := by
  rw [proofArgs_bytes]
  have address : BitVec.ofNat 64 i * 48#64 + b.proofs.data = (b.proofs.item 48 i).base :=
    b.proofs.scaled i 48
  constructor <;> simp (config := {decide := true}) [proofArgsOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    reg_advance,reg_put,product,show s.reg 0#5 = 0 from reg_zero s,BitVec.add_assoc,ptr,place,cursor,address,b.point_base]

#print axioms commitArgs_effect
#print axioms proofArgs_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
