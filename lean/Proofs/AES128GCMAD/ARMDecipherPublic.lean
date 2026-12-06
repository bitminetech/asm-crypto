import Proofs.AES128GCMAD.ARMDecipher
import Proofs.AES128GCMAD.ARMAuthPublic

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters ctr_xor_public_trace)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase inputBuffer outputBuffer)
open Crypto.HMACSHA256 (regionSlice)

theorem payload_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    (ciphertextPayload a).base = (ciphertextPayload b).base ∧ (openedPayload a).base = (openedPayload b).base := by
  constructor
  · simp only [ciphertextPayload, regionSlice, inputBuffer]
    rw [same.registers .x2 (by simp), same.sealedOffset]
  · simp only [openedPayload, regionSlice, outputBuffer]
    rw [same.registers .x4 (by simp)]

theorem decipher_public_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t c d : State} {left right : List InstructionObservation} (x : DecipherEntry a s c) (y : DecipherEntry b t d)
    (first : DecipherTrace (base := base) c left) (second : DecipherTrace (base := base) d right) : left = right := by
  have stack := workspace_public same
  obtain ⟨source, target⟩ := payload_public same
  have sameCount : payloadCount a = payloadCount b := by simp only [payloadCount, same.sealedCount]
  have count : c.readReg64 .x4 = d.readReg64 .x4 := BitVec.eq_of_toNat_eq (x.count.trans (sameCount.trans y.count.symm))
  have args : PublicRegisters [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 30#5] c d := by
    refine ⟨x.pc.trans y.pc.symm, x.stack.trans (stack.trans y.stack.symm), ?_⟩
    intro r publicReg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at publicReg
    rcases publicReg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact x.schedule.trans (stack.trans y.schedule.symm)
    · exact x.counter.trans ((congrArg (· + 800#64) stack).trans y.counter.symm)
    · exact x.source.trans (source.trans y.source.symm)
    · exact x.target.trans (target.trans y.target.symm)
    · exact count
    · exact x.mode.trans y.mode.symm
    · exact x.returns.trans y.returns.symm
  rw [first.visit, second.visit]
  exact ctr_xor_public_trace args x.pc first.access second.access x.live y.live first.image second.image

end Crypto.AES128GCMAD.ARM64
