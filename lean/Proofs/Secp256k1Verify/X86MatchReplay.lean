import Proofs.Secp256k1Verify.X86CheckX

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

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


open Sign.X86_64 (fetchWords reduction fetch_effect reduction_public fetch_public Allowed fetch_grants reduction_grants accesses)

private theorem compare_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (w : Allowed a false (s.regs.get .rsp + 544#64)) : DataGrants a compareR s := by
  have e₀ := w 0
  have e₁ := w 1
  have e₂ := w 2
  have e₃ := w 3
  simp [BitVec.add_assoc] at e₀ e₁ e₂ e₃
  simp (config := {decide := true}) [compareR,DataGrants,ECDH.X86_64.observes,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,
    Cpu.readMem,Cpu.setReg,Cpu.setRip,Cpu.undefBit,Regs.get_set_ne,BitVec.add_assoc]
  exact ⟨e₀,e₁,e₂,e₃⟩

theorem CompareStart.replay {base a s} (h : CompareStart base a s) :
    LinkedReplay (family base) a s (parentTrace checkX s) (runOps checkX s) := by
  have c := h.context
  refine fragment_replay compare_checked h.pc c.point.code.loaded c.point.code.rights ?_ h.checked.live
  change DataGrants a (prefixX ++ compareR) s
  rw [data_grants_append]
  refine ⟨?_,compare_grants h.reduced.live ?_⟩
  · rw [prefixX,data_grants_append]
    have f := fetch_effect s 480 h.live
    refine ⟨fetch_grants _ h.live (c.read_slot 480 (by decide)),reduction_grants f.live ?_⟩
    rw [f.saved .r15 (by decide) (by decide) (by decide) (by decide)]
    exact c.read_pool
  · rw [h.reduced.stack]
    exact c.read_slot 544 (by decide)

end Crypto.Secp256k1.Verify.X86_64
