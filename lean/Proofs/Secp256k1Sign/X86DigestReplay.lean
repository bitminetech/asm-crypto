import Proofs.Secp256k1Sign.X86ExitAccess
import Proofs.Secp256k1Sign.X86Digest
import Proofs.Secp256k1Sign.X86PointArgs

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Baseline (Authority)
open ECDH.X86_64 (DataGrants data_grants_append parentTrace)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (dataEvents DataPermitted data_grants_of_events localAccesses loadWord execute_append)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.PublicKey (orderWords)

open ECDH.X86_64 (trace_append)

attribute [local irreducible] runOps parentTrace

theorem digest_public {s t : Cpu} (pc : s.rip = t.rip) (ptr : s.regs.get .rsi = t.regs.get .rsi)
    (base : s.regs.get .r15 = t.regs.get .r15) (a : DigestReady s) (b : DigestReady t) :
    parentTrace digestCode s = parentTrace digestCode t := by
  have left := read_input .hash s a.live
  have right := read_input .hash t b.live
  have input := input_public .hash pc ptr a.live b.live
  have red := reduction_public (s := runOps (loadInput .hash) s) (t := runOps (loadInput .hash) t)
    (by rw [left.pc,right.pc,pc])
    (by rw [left.saved .r15 (by decide) (by decide) (by decide) (by decide),
      right.saved .r15 (by decide) (by decide) (by decide) (by decide),base]) left.live right.live
  rw [digestCode,trace_append _ _ s,trace_append _ _ t,input,red]

private theorem hash_data (s : Cpu) (live : s.ms = none) :
    dataEvents (loadInput .hash) s = some (accesses false (s.regs.get .rsi)) := by
  simp (config := {decide := true}) [loadInput,loadLimb,Source.off,Source.width,Source.first,Source.base,
    accesses,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,BitVec.add_assoc]

theorem digest_replay {os base s a} (pc : s.rip = base + 149#64)
    (code : BoundCode os base a s) (h : DigestReady s)
    (read : Allowed a false (s.regs.get .rsi)) (pool : Allowed a false (s.regs.get .r15)) :
    LinkedReplay (family os base) a s (parentTrace digestCode s) (runOps digestCode s) := by
  have ok := block_checked os (off := 149) (by decide +kernel) (digest_bytes os)
  apply fragment_replay ok pc code.loaded code.rights _ (digest_effect h).live
  have f := read_input .hash s h.live
  rw [digestCode,data_grants_append]
  refine ⟨DataGrants.of_legacy (by decide +kernel) (data_grants_of_events (hash_data _ h.live) read.granted),
    reduction_grants f.live ?_⟩
  rw [f.saved .r15 (by decide) (by decide) (by decide) (by decide)]
  exact pool

theorem private_store_replay {os base s a} (pc : s.rip = base + 117#64)
    (code : BoundCode os base a s) (live : s.ms = none)
    (write : Allowed a true (s.regs.get .rsp + 424#64)) :
    LinkedReplay (family os base) a s (parentTrace (storeWords 424) s) (runOps (storeWords 424) s) :=
  fragment_replay (block_checked os (off := 117) (by decide +kernel) (store_bytes os).1)
    pc code.loaded code.rights (store_grants _ live write) (store_effect _ _ live).live

end Crypto.Secp256k1.Sign.X86_64
