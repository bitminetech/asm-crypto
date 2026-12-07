import Proofs.SHA512Blocks.RISCV64OrdinaryOneShotEqual
import Proofs.SHA512Blocks.SeedDigestAgreement

namespace Crypto.SHA512Blocks.RISCV64.Caller.Seed

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.SHA512OneShot.RISCV64 (CallABIResult)

def descriptor (seed : Vector UInt8 32) : ByteList :=
  ⟨56, 24, ⟨seed.toArray⟩⟩

structure Result (input out : CPU) (seed : Vector UInt8 32) : Prop where
  digest : ∀ i : Fin 64, out.mem.read8 (input.reg 11#5 + BitVec.ofNat 64 i.val) =
    (hashSeed seed)[i.val].toBitVec
  abi : CallABIResult input out

set_option maxRecDepth 16384 in
private theorem functional {base : Addr} (c : Invocation base) (seed : Vector UInt8 32)
    (encoding : c.message = descriptor seed) :
    Result c.view (arbitraryDone c.view c.message.bytes.size) seed := by
  have native := ordinarySerialResult c
  have reference : Crypto.Reference.SHA512Digest.hash c.message.bytes.data = hashSeed seed := by
    rw [encoding]
    exact Crypto.SHA512Blocks.seedDigestAgreement seed
  exact ⟨fun i => (native.digest i).trans
    (congrArg (fun v : Vector UInt8 64 => v[i.val].toBitVec) reference), native.abi⟩

set_option maxRecDepth 16384 in
theorem matched {base : Addr} (a b : Invocation base) (seedA seedB : Vector UInt8 32)
    (encodingA : a.message = descriptor seedA) (encodingB : b.message = descriptor seedB)
    (stack : a.view.reg 2#5 = b.view.reg 2#5) (source : a.view.reg 10#5 = b.view.reg 10#5)
    (output : a.view.reg 11#5 = b.view.reg 11#5) :
    ∃ events outA outB, BorrowedSailTrace a.memory.scope.protected a.view events outA ∧
      BorrowedSailTrace b.memory.scope.protected b.view events outB ∧
      Result a.view outA seedA ∧ Result b.view outB seedB ∧ events.length ≤ 44976 := by
  have offset : a.message.offset = b.message.offset := by rw [encodingA, encodingB]; rfl
  have sizeA : a.message.bytes.size = 32 := by simp [encodingA, descriptor]
  have sizeB : b.message.bytes.size = 32 := by simp [encodingB, descriptor]
  obtain ⟨events, pathA, pathB, bound⟩ := ordinaryWrapperMatched a b stack source output offset (sizeA.trans sizeB.symm)
  have noFull : a.message.bytes.size / 128 = 0 := by rw [sizeA]
  simp only [noFull, Nat.mul_zero, Nat.zero_add] at bound
  exact ⟨events, _, _, pathA, pathB, functional a seedA encodingA, functional b seedB encodingB, bound⟩

end Crypto.SHA512Blocks.RISCV64.Caller.Seed
