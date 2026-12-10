import Proofs.BlsG1Uncompress.X86InfinityValues
import Proofs.BlsG1Uncompress.X86InvalidReference

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg.ARM64 (readWords)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem infinity_return_matches_reference (base : Val) (input s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 0x70#64)
    (header : (input.mem.readSize .b (input.regs.get .rdi)) &&& 255#64 = 192#64)
    (validTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (byteView input.mem) (input.regs.get .rdi))) 1 = true)
    (literal : (readWords (byteView s.mem) (base + BitVec.ofNat 64 x86OneDelta)).bytes =
      EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus))
    (srcValid : (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6).Valid)
    (xValid : (copiedRegion (s.regs.get .rbp) 6).Valid)
    (yValid : (copiedRegion (s.regs.get .rbp + 48#64) 6).Valid)
    (zValid : (copiedRegion (s.regs.get .rbp + 96#64) 6).Valid)
    (xSource : (copiedRegion (s.regs.get .rbp) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6))
    (ySource : (copiedRegion (s.regs.get .rbp + 48#64) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6))
    (sourceAwayX : ∀ p, (Region.mk (base + BitVec.ofNat 64 x86OneDelta) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp) 6).Contains p)
    (xAwayY : ∀ p, (Region.mk (s.regs.get .rbp) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp + 48#64) 6).Contains p)
    (xAwayZ : ∀ p, (Region.mk (s.regs.get .rbp) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp + 96#64) 6).Contains p)
    (yAwayZ : ∀ p, (Region.mk (s.regs.get .rbp + 48#64) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp + 96#64) 6).Contains p)
    (target : canonical (base + 0x3d3#64) = true)
    (returnTarget :
      let s1 := execute OneSite.infinityX.code s
      let s2 := execute OneSite.infinityY.code s1
      let s3 := execute zeroCode s2
      canonical (s3.mem.readSize .q (s.regs.get .rsp + 216#64 + 48#64)) = true) :
    let s1 := execute OneSite.infinityX.code s
    let s2 := execute OneSite.infinityY.code s1
    let s3 := execute zeroCode s2
    let out := execute (ReturnLane true) (step infinityJump s3)
    Crypto.BlsG1Uncompress.reference (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (byteView input.mem) (input.regs.get .rdi)) =
      some ⟨(readWords (byteView out.mem) (s.regs.get .rbp)).bytes,
        (readWords (byteView out.mem) (s.regs.get .rbp + 48#64)).bytes,
        (readWords (byteView out.mem) (s.regs.get .rbp + 96#64)).bytes⟩ ∧ out.regs.get .rax = 0#64 := by
  let s1 := execute OneSite.infinityX.code s
  let s2 := execute OneSite.infinityY.code s1
  let s3 := execute zeroCode s2
  let out := execute (ReturnLane true) (step infinityJump s3)
  have values := infinity_store_values base s live pc srcValid xValid yValid zValid xSource ySource
    sourceAwayX xAwayY xAwayZ yAwayZ
  have returned := infinity_return_memory base s live pc target returnTarget
  have ref := valid_infinity_reference input header validTail
  change Crypto.BlsG1Uncompress.reference _ = some ⟨(readWords (byteView out.mem) _).bytes,
    (readWords (byteView out.mem) _).bytes, (readWords (byteView out.mem) _).bytes⟩ ∧ out.regs.get .rax = _
  rw [returned.1, values.1, values.2.1, values.2.2, literal]
  exact ⟨ref, returned.2⟩

end Crypto.BlsG1Uncompress.X86_64
