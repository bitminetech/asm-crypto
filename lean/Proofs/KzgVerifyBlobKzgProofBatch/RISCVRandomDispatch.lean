import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomHash
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue


set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash

open Crypto.Baseline (Region Address Authority)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.HMACSHA256.RISCV64 (ShaResources establish_sha_entry ShaCode)
open Crypto.RISCV64
open Crypto.HMACSHA256.RISCV64 (shaInstructionEvents ProgramExecution)

abbrev Log := List (List Access)

structure Run (base : Addr) (msg : ByteList) (s u : CPU) (events : Log) : Prop where
  path : ProgramExecution (hashSegment base) s events u
  count : events.length = callSteps msg.bytes.size
  result : HashCall base s u msg
  entry : CallerEntry base s msg msg.size
  returned : runUntilReturn base s (callSteps msg.bytes.size) = some u
  shape : events = shaInstructionEvents (callCode msg.bytes.size) s

structure Resources (base : Address) (msg : ByteList)  (s : CPU) : Prop where
  rights : ShaResources base s msg.size
  code : ShaCode base s.mem
  aligned : (s.reg 1).toNat % 2 = 0
  placement : Crypto.RISCV64.SailPort.CallerPlacement base s msg.size

variable {base : Address} {s u t z : CPU} {m b : ByteList} {l k : Log}
  {r : Region} {n : Nat} {batch : Batch}

theorem Resources.run (h : Resources base (Transcript.request batch) s)
    (msg : Transcript.Message r n batch)
    (input : EncodedByteList s.mem (s.reg 10) (Transcript.request batch))
    (pc : s.pc = base) :
    ∃ u l, Run base (Transcript.request batch) s u l := by
  have entry := establish_sha_entry msg.fits (Nat.le_refl _) msg.small msg.limit input h.rights h.code pc h.aligned
  obtain ⟨out,events,path,len,result,grant,ret,shape⟩ := execute_hash _ _ _ entry
  exact ⟨out,events,path,len,result,grant,ret,shape⟩

theorem Run.digest (h : Run base m s u l) :
    digestAt u.mem (s.reg 11) = (Crypto.Reference.sha256 m).2 := by
  exact h.result.result

theorem Run.public (h : Run base m s u l) (g : Run base b t z k)
    (len : m.bytes.size = b.bytes.size) (offset : m.offset = b.offset)
    (stack : s.reg 2 = t.reg 2) (src : s.reg 10 = t.reg 10) (dst : s.reg 11 = t.reg 11)
    (link : s.reg 1 = t.reg 1) :
    l = k := by
  rw [h.shape,g.shape]
  apply same_trace h.entry g.entry
  refine ⟨⟨h.entry.pc.trans g.entry.pc.symm,?_⟩,len,?_⟩
  · intro reg hr
    simp only [publicRegs,entryPublicRegs,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h₀ | h₁ | h₂ | ha | hb <;> subst reg
    · exact (reg_zero s).trans (reg_zero t).symm
    · exact link
    · exact stack
    · exact src
    · exact dst
  · unfold inputPayload
    rw [h.entry.offsetValue,g.entry.offsetValue,offset,src]

#print axioms Resources.run
#print axioms Run.digest
#print axioms Run.public
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash
