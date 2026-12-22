import Proofs.Secp256k1Sign.X86SeedGrant
import Proofs.Secp256k1Verify.X86Literal

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.Poly1305.X86_64 (dataEvents data_grants_of_events localAccesses)
open Sign.X86_64 (copyData copy_allowed accesses)
variable {a : Authority} {s : Cpu}

theorem one_grants (live : s.ms = none) (w : Allowed a true (s.regs.get .rsp + 768#64)) :
    DataGrants a storeOne s := by
  have events : dataEvents storeOne s = some (accesses true (s.regs.get .rsp + 768#64)) := by
    simp (config := {decide := true}) [storeOne,accesses,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,
      BitVec.add_assoc]
  apply DataGrants.of_legacy (by decide +kernel)
  exact data_grants_of_events events (w.granted)

theorem literal_grants (j : Literal) (live : s.ms = none) (w : Allowed a true (s.regs.get .rsp + j.slot))
    (read : Allowed a false (literalPtr s j)) :
    DataGrants a (loadLiteral j) s := by
  have events : dataEvents (loadLiteral j) s =
      some (copyData (literalPtr s j) (s.regs.get .rsp + j.slot)) := by
    cases j <;> simp (config := {decide := true}) [loadLiteral,literalPtr,literalBase,Literal.delta,
      Literal.src,Literal.slot,Literal.dst,copyData,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Regs.get_set_ne,BitVec.add_assoc]
  apply DataGrants.of_legacy (by cases j <;> decide +kernel)
  exact data_grants_of_events events (copy_allowed read w)


end Crypto.Secp256k1.Verify.X86_64
