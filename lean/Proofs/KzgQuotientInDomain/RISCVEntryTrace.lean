import Proofs.KzgBatchInverse.RISCVEntryTrace
import Proofs.KzgQuotientInDomain.RISCVReserve

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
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

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.X25519.Invert.RISCV64 (Op observations scalar)
theorem args_public (s t : CPU) (pc : s.pc = t.pc) :
    observations pointers s = observations pointers t := by
  simp (config := {decide := true}) [observations,pointers,setupOps,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store]

theorem entry_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    entryEvents c.entry = entryEvents d.entry ∧ (entryEvents c.entry).length ≤ 24 := by
  have pc : c.entry.pc = d.entry.pc := same.base
  have sp : c.entry.reg 2#5 = d.entry.reg 2#5 := congrArg Stack.top same.stack
  unfold entryEvents
  constructor
  · have a := save_effect c.entry
    have b := save_effect d.entry
    have eq : (saved c.entry).pc = (saved d.entry).pc := by rw [a.pc,b.pc,pc]
    rw [capture_bytes,BatchInverse.RISCV64.trace_cat,BatchInverse.RISCV64.trace_cat,
      show observations saveCode c.entry = observations saveCode d.entry from BatchInverse.RISCV64.save_public pc sp]
    unfold saved at eq
    rw [args_public _ _ eq]
  · change 24 ≤ 24
    decide

end Crypto.Kzg.QuotientInDomain.RISCV64
