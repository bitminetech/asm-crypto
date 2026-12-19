import Proofs.Secp256k1Sign.RISCVOutputAccess
import Proofs.Secp256k1Verify.RISCVLiteral

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Sign.RISCV64 (initialAccesses grants_from_initial StoreAccess)
variable {s : CPU}

theorem one_grants (h : StoreAccess s 768#64) : DataGrants storeOne s := by
  apply grants_from_initial (m := s.mem) _ (fun _ h => h)
  simp (config := {decide := true}) [storeOne,initialAccesses,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,BitVec.add_assoc]
  exact ⟨by simpa [CPU.reg,BitVec.add_assoc] using h 0,
    by simpa [CPU.reg,BitVec.add_assoc] using h 1,
    by simpa [CPU.reg,BitVec.add_assoc] using h 2,
    by simpa [CPU.reg,BitVec.add_assoc] using h 3⟩

theorem literal_grants (j : Literal) (wr : StoreAccess s j.slot) (read : Readable s.mem (literalPtr s j)) :
    DataGrants (loadLiteral j) s := by
  apply grants_from_initial (m := s.mem) _ (fun _ h => h)
  have r0 := read 0
  have w0 := wr 0
  have r1 := read 1
  have w1 := wr 1
  have r2 := read 2
  have w2 := wr 2
  have r3 := read 3
  have w3 := wr 3
  cases j <;> simp (config := {decide := true}) [loadLiteral,literalPtr,literalBase,Literal.delta,
    Literal.slot,Literal.src,Literal.dst,initialAccesses,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,BitVec.add_assoc] at r0 w0 r1 w1 r2 w2 r3 w3 ⊢
  all_goals exact ⟨r0,w0,r1,w1,r2,w2,r3,w3⟩


end Crypto.Secp256k1.Verify.RISCV64
