import Proofs.SHA512Blocks.X86OrdinaryOneShotEqual
import Proofs.SHA512Blocks.SeedDigestAgreement

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (hashSeed)

def seedDescriptor (seed : Vector UInt8 32) : ByteList :=
  ⟨56, 24, ⟨seed.toArray⟩⟩

namespace Seed

structure Result {base : Val} {authority : Authority} (input : Cpu) (seed : Vector UInt8 32)
    (entry : CallerEntry base input (seedDescriptor seed) 56 authority) (out : Cpu) : Prop where
  digest : ∀ i : Fin 64, out.mem.read (input.regs.get .rsi + BitVec.ofNat 64 i.val) =
    (hashSeed seed)[i.val].toBitVec
  abi : ABI input out
  shared : ∀ p, (callScope base input 56).shared p → out.mem.read p = input.mem.read p

set_option maxRecDepth 16384 in
private theorem functional {base : Val} {s : Cpu} {a : Vector UInt8 32} {auth : Authority}
    (entry : CallerEntry base s (seedDescriptor a) 56 auth) {events}
    (replay : LinkedReplay base (logicalAuthority base s (seedDescriptor a) 56) s events
      (arbitraryDone s (ordinaryLength (seedDescriptor a)))) :
    Result s a entry (arbitraryDone s (ordinaryLength (seedDescriptor a))) := by
  let call : Invocation base := ⟨s, seedDescriptor a, 56, auth, entry⟩
  let found := ordinarySerialResult call replay
  have reference := Crypto.SHA512Blocks.seedDigestAgreement a
  exact ⟨fun i => (found.digest i).trans
    (congrArg (fun value : Vector UInt8 64 => value[i.val].toBitVec) reference), found.abi, found.shared⟩

set_option maxRecDepth 16384 in
theorem matched {base : Val} {s t : Cpu} {a b : Vector UInt8 32} {authA authB : Authority}
    (admittedA : CallerEntry base s (seedDescriptor a) 56 authA)
    (admittedB : CallerEntry base t (seedDescriptor b) 56 authB)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (descriptor : s.regs.get .rdi = t.regs.get .rdi)
    (output : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events outS outT,
      LinkedReplay base (logicalAuthority base s (seedDescriptor a) 56) s events outS ∧
      LinkedReplay base (logicalAuthority base t (seedDescriptor b) 56) t events outT ∧
      Result s a admittedA outS ∧ Result t b admittedB outT ∧ events.length ≤ 25000 := by
  have length : (seedDescriptor a).bytes.size = (seedDescriptor b).bytes.size := by simp [seedDescriptor]
  obtain ⟨events, traceA, traceB, bound⟩ := ordinaryCallMatched admittedA admittedB stack descriptor output rfl length
  have noFull : (seedDescriptor a).bytes.size / 128 = 0 := by simp [seedDescriptor]
  simp only [noFull, Nat.mul_zero, Nat.zero_add] at bound
  exact ⟨events, _, _, traceA, traceB, functional admittedA traceA, functional admittedB traceB, bound⟩

end Seed
end Crypto.SHA512Blocks.X86_64.Caller
