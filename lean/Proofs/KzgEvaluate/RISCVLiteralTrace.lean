import Proofs.KzgEvaluate.RISCVLiteral
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem Running.accAddress (r : Running c s) : s.reg 2#5 + 64#64 = (acc c.frame).base := by
  rw [r.regs.stack];rfl

open Crypto.X25519.Invert.RISCV64 (DataGrants)
open Crypto.ARM64.Imported (canWrite_write64)

theorem literal_grants (s : CPU) (b : Bool)
    (w : ∀ j < 4, (Access.write (s.reg 2#5 + 64#64 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) :
    DataGrants (literalCode b) s := by
  cases b <;> simp (config := {decide := true}) [literalCode,exponent_bytes,reciprocal_bytes,exponentOps,reciprocalOps,Crypto.RISCV64.Width.store,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,DataGrants,Access.permitted,canWrite_write64]
  all_goals simpa (config := {decide := true}) [CPU.reg,Access.permitted,BitVec.add_assoc] using And.intro (w 0 (by decide)) (And.intro (w 1 (by decide))
    (And.intro (w 2 (by decide)) (w 3 (by decide))))

theorem literal_public (s t : CPU) (b : Bool) (pc : s.pc = t.pc) (dst : s.reg 2#5 = t.reg 2#5) :
    literalEvents b s = literalEvents b t ∧ (literalEvents b s).length ≤ 7 := by
  simp (config := {decide := true}) [CPU.reg] at dst
  cases b <;> simp (config := {decide := true}) [literalCode,exponent_bytes,reciprocal_bytes,exponentOps,reciprocalOps,Crypto.RISCV64.Width.store,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,literalEvents,observations,pc,dst]


end Crypto.Kzg.Evaluate.RISCV64
