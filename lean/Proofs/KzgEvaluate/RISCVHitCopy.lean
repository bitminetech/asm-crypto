import Proofs.KzgEvaluate.RISCVSkip
namespace Crypto.Kzg.Evaluate.RISCV64

open Crypto.Kzg.BatchInverse (Stored residue stored_transfer)
open Crypto.BlsG1Neg (copiedMemory)
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000


open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

def polyAddr (s : CPU) := (s.reg 23#5 <<< 5) + s.reg 18#5

structure HitCopied (s t : CPU) : Prop where
  pc : t.pc = s.pc + 22#64
  stable : ∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → t.reg r = s.reg r
  memory : t.mem = copiedMemory 4 s.mem (polyAddr s) (s.reg 9#5)

theorem hit_effect (s : CPU) : HitCopied s (execute hitCopy s) := by
  rw [hitCopy_bytes]
  constructor
  case stable =>
    intro r n m
    have a : 11 ≠ r.toNat := fun e => n (BitVec.eq_of_toNat_eq e.symm)
    have b : 12 ≠ r.toNat := fun e => m (BitVec.eq_of_toNat_eq e.symm)
    simp (config := {decide := true}) [hitCopyOps,execute,scalar,Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,CPU.write,a,b]
  all_goals simp (config := {decide := true}) [hitCopyOps,execute,scalar,Op.step,polyAddr,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,CPU.write,BitVec.add_assoc,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,copiedMemory]

open Crypto.RISCV64 (Access)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Crypto.ARM64.Imported (canWrite_write64 canRead_write64)
theorem hit_grants (s : CPU)
    (r : ∀ j < 4, (Access.read (polyAddr s + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true)
    (z : ∀ j < 4, (Access.write (s.reg 9#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) :
    DataGrants hitCopy s := by
  rw [hitCopy_bytes]
  simp (config := {decide := true}) [hitCopyOps,Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,DataGrants,Access.permitted,canWrite_write64,canRead_write64]
  have a := r 0 (by decide)
  have b := r 1 (by decide)
  have c := r 2 (by decide)
  have d := r 3 (by decide)
  have e := z 0 (by decide)
  have f := z 1 (by decide)
  have g := z 2 (by decide)
  have h := z 3 (by decide)
  simp (config := {decide := true}) [polyAddr,CPU.reg,Access.permitted] at a b c d e f g h
  simp [a,b,c,d,e,f,g,h]
  repeat' first | apply And.intro | apply canRead_write64 | apply canWrite_write64 | assumption | exact b.2 | exact c.2 | exact d.2 | exact f.2 | exact g.2 | exact h.2

theorem hit_public (s t : CPU) (pc : s.pc = t.pc) (dst : s.reg 9#5 = t.reg 9#5)
    (roots : s.reg 18#5 = t.reg 18#5) (idx : s.reg 23#5 = t.reg 23#5) :
    observations hitCopy s = observations hitCopy t ∧ (observations hitCopy s).length ≤ 30 := by
  rw [hitCopy_bytes]
  simp (config := {decide := true}) [CPU.reg] at dst roots idx
  simp (config := {decide := true}) [hitCopyOps,Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,observations,pc,dst,roots,idx]

end Crypto.Kzg.Evaluate.RISCV64
