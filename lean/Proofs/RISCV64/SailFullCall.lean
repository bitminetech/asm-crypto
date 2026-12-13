import Proofs.RISCV64.ModeledBaseline

namespace Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (memoryBytes32)
open EthLib.Cryptography.Hash.Sha256

def digestAt (s out : CPU) : Vector UInt8 32 :=
  (memoryBytes32 out.mem (s.reg 11)).map UInt8.ofBitVec

theorem digestAt_eq (s out : CPU) (message : Crypto.Reference.ByteList)
    (bound : message.bytes.size < 2^61) (result : CallResult s out message) :
    digestAt s out = hash32 message.bytes := by
  unfold digestAt
  rw [result.digest]
  simp only [Crypto.Reference.sha256, Crypto.Reference.digest, if_neg (Nat.not_le.mpr bound), Vector.map_map]
  apply Vector.ext
  intro i hi
  simp

/-- Functional SHA-256 in the symbolic memory model for every valid caller
object. Board placement is the separate obligation in native_first_return. -/
theorem symbolic_first_return {base s message extent} (entry : CallerEntry base s message extent) :
    ∃ out, runUntilReturn base s (callSteps message.bytes.size) = some out ∧
      CallResult s out message ∧ FrameResult s out ∧
      digestAt s out = hash32 message.bytes ∧
      EthLib.Base.packBytes (digestAt s out) = Spec.hash message.bytes := by
  obtain ⟨out,ran,result,frame⟩ := caller_result base s message extent entry
  have digest := digestAt_eq s out message entry.length result
  exact ⟨out,ran,result,frame,digest,digest ▸ hash32_eq_spec message.bytes entry.length⟩

theorem native_first_return {base s m message extent} (entry : SailEntry base s m message extent) :
    ∃ final out, (runToReturn (callSteps message.bytes.size)).run m = .ok true final ∧
      StateAgrees final out ∧ SystemRegistersAgree m final ∧
      CallResult s out message ∧ FrameResult s out ∧ digestAt s out = hash32 message.bytes ∧
      EthLib.Base.packBytes (digestAt s out) = Spec.hash message.bytes := by
  obtain ⟨final,out,ran,view,sys,result,frame⟩ :=
    sha256_sail_call_full entry.caller entry.placement entry.board entry.state
  have digest := digestAt_eq s out message entry.caller.length result
  exact ⟨final,out,ran,view,sys,result,frame,digest,digest ▸ hash32_eq_spec message.bytes entry.caller.length⟩

theorem native_scheduled_noninterference
    {base s t left right a b n k}
    (leftEntry : SailEntry base s left a n) (rightEntry : SailEntry base t right b k)
    (publicData : SamePublicCall s t a b)
    (leftEnv : BorrowedEnvironment base s n) (rightEnv : BorrowedEnvironment base t k)
    (timing : TimingProfile) :
    ∃ leftFinal leftOut rightFinal rightOut events cost,
      runScheduled leftEnv.schedule timing 0 left s (callSteps a.bytes.size) =
        some (leftFinal,leftOut,events,cost) ∧
      runScheduled rightEnv.schedule timing 0 right t (callSteps b.bytes.size) =
        some (rightFinal,rightOut,events,cost) ∧
      StateAgrees leftFinal leftOut ∧ StateAgrees rightFinal rightOut ∧
      SystemRegistersAgree left leftFinal ∧ SystemRegistersAgree right rightFinal ∧
      CallResult s leftOut a ∧ CallResult t rightOut b ∧
      digestAt s leftOut = hash32 a.bytes ∧ digestAt t rightOut = hash32 b.bytes ∧
      EthLib.Base.packBytes (digestAt s leftOut) = Spec.hash a.bytes ∧
      EthLib.Base.packBytes (digestAt t rightOut) = Spec.hash b.bytes := by
  obtain ⟨lf,lo,lr,lv,ls,la,_⟩ :=
    sha256_sail_scheduled_full leftEntry.caller leftEntry.placement leftEnv timing leftEntry.board leftEntry.state
  obtain ⟨rf,ro,rr,rv,rs,ra,_⟩ :=
    sha256_sail_scheduled_full rightEntry.caller rightEntry.placement rightEnv timing rightEntry.board rightEntry.state
  have events := caller_public_trace base s t a b n k leftEntry.caller rightEntry.caller publicData
  have cost := call_public_cost timing base s t a.bytes b.bytes leftEntry.caller.decoded_layout.1
    rightEntry.caller.decoded_layout.1 publicData.regs publicData.count publicData.payload
  rw [← events, ← cost] at rr
  have dl := digestAt_eq s lo a leftEntry.caller.length la
  have dr := digestAt_eq t ro b rightEntry.caller.length ra
  exact ⟨lf,lo,rf,ro,_,_,lr,rr,lv,rv,ls,rs,la,ra,dl,dr,
    dl ▸ hash32_eq_spec a.bytes leftEntry.caller.length,
    dr ▸ hash32_eq_spec b.bytes rightEntry.caller.length⟩

end Crypto.RISCV64.SailPort
