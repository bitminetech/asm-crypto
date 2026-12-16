import Proofs.KzgEvaluate.RISCVSearch
import Proofs.KzgEvaluate.LiteralStore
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

def literalCode (b : Bool) := if b then reciprocal else exponent
def literalStart (b : Bool) := if b then site .factor + 4 else tickOut true
def literalNext (b : Bool) := startPC (if b then .finish else .power)
def wroteLiteral (b : Bool) (s : CPU) := execute (literalCode b) s
def literalEvents (b : Bool) (s : CPU) := observations (literalCode b) s

theorem literal_effect (s : CPU) (b : Bool) :
    let t := wroteLiteral b s
    t.mem = writeLimbs s.mem (s.reg 2#5+64#64) (literalWords b) ∧
    t.pc = s.pc + (if b then 12#64 else 10#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧ t.reg 22#5 = s.reg 22#5 := by
  cases b <;> simp (config := {decide := true}) [wroteLiteral,literalCode,literalWords,writeLimbs,wordAt,
    exponent_bytes,reciprocal_bytes,exponentOps,reciprocalOps,writeWords,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store,CPU.reg,CPU.put,CPU.advance,CPU.write,BitVec.add_assoc]

end Crypto.Kzg.Evaluate.RISCV64
