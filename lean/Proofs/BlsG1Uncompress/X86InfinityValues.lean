import Proofs.BlsG1Uncompress.X86InfinityStoreReturn
import Proofs.BlsG1Uncompress.InfinityStoreValues

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem infinity_store_values (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 0x70#64)
    (srcValid : (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6).Valid)
    (xValid : (copiedRegion (s.regs.get .rbp) 6).Valid)
    (yValid : (copiedRegion (s.regs.get .rbp + 48#64) 6).Valid)
    (zValid : (copiedRegion (s.regs.get .rbp + 96#64) 6).Valid)
    (xSource : (copiedRegion (s.regs.get .rbp) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6))
    (ySource : (copiedRegion (s.regs.get .rbp + 48#64) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6))
    (sourceAwayX : ∀ p, (Region.mk (base + BitVec.ofNat 64 x86OneDelta) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp) 6).Contains p)
    (xAwayY : ∀ p, (Region.mk (s.regs.get .rbp) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp + 48#64) 6).Contains p)
    (xAwayZ : ∀ p, (Region.mk (s.regs.get .rbp) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp + 96#64) 6).Contains p)
    (yAwayZ : ∀ p, (Region.mk (s.regs.get .rbp + 48#64) 48).Contains p → ¬(copiedRegion (s.regs.get .rbp + 96#64) 6).Contains p) :
    let s1 := execute OneSite.infinityX.code s
    let s2 := execute OneSite.infinityY.code s1
    let out := execute zeroCode s2
    (readWords (byteView out.mem) (s.regs.get .rbp)).bytes =
        (readWords (byteView s.mem) (base + BitVec.ofNat 64 x86OneDelta)).bytes ∧
      (readWords (byteView out.mem) (s.regs.get .rbp + 48#64)).bytes =
        (readWords (byteView s.mem) (base + BitVec.ofNat 64 x86OneDelta)).bytes ∧
      (readWords (byteView out.mem) (s.regs.get .rbp + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0 := by
  let x := OneSite.infinityX
  let y := OneSite.infinityY
  let s1 := execute x.code s
  let s2 := execute y.code s1
  let out := execute zeroCode s2
  have first := one_replay_frame x base s live pc
  have pc1 : s1.rip = base + BitVec.ofNat 64 y.offset := by
    rw [first.2.2.2, pc]; simp [x, y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have second := one_replay_frame y base s1 first.2.2.1 pc1
  have output1 : s1.regs.get .rbp = s.regs.get .rbp := first.2.1
  have output2 : s2.regs.get .rbp = s.regs.get .rbp := second.2.1.trans output1
  have mem1 : byteView s1.mem = copyWords (byteView s.mem) (s.regs.get .rbp) (base + BitVec.ofNat 64 x86OneDelta) 6 := by
    simpa [x, OneSite.destination] using store_one x base s live pc srcValid xValid xSource
  have mem2 : byteView s2.mem = copyWords (byteView s1.mem) (s.regs.get .rbp + 48#64) (base + BitVec.ofNat 64 x86OneDelta) 6 := by
    have fits : (copiedRegion (y.destination s1) 6).Valid := by simpa [y, OneSite.destination, output1] using yValid
    have apart : (copiedRegion (y.destination s1) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6) := by
      simpa [y, OneSite.destination, output1] using ySource
    simpa [y, OneSite.destination, output1] using store_one y base s1 first.2.2.1 pc1 srcValid fits apart
  have mem3 : byteView out.mem = writeWords (byteView s2.mem) (s.regs.get .rbp + 96#64) (fun _ => 0#64) 6 := by
    rw [zero_output s2 second.2.2.1, output2]
  change (readWords (byteView out.mem) (s.regs.get .rbp)).bytes =
      (readWords (byteView s.mem) (base + BitVec.ofNat 64 x86OneDelta)).bytes ∧
    (readWords (byteView out.mem) (s.regs.get .rbp + 48#64)).bytes =
      (readWords (byteView s.mem) (base + BitVec.ofNat 64 x86OneDelta)).bytes ∧
    (readWords (byteView out.mem) (s.regs.get .rbp + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0
  rw [mem3, mem2, mem1]
  exact Crypto.BlsG1Uncompress.infinity_stored_values (byteView s.mem) (base + BitVec.ofNat 64 x86OneDelta)
    (s.regs.get .rbp) (s.regs.get .rbp + 48#64) (s.regs.get .rbp + 96#64)
    srcValid xValid yValid zValid xValid yValid sourceAwayX xAwayY xAwayZ yAwayZ

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
/-- The success jump and epilogue do not change the bytes written by the infinity stores. -/
theorem infinity_return_memory (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 0x70#64) (target : canonical (base + 0x3d3#64) = true)
    (returnTarget :
      let s1 := execute OneSite.infinityX.code s
      let s2 := execute OneSite.infinityY.code s1
      let s3 := execute zeroCode s2
      canonical (s3.mem.readSize .q (s.regs.get .rsp + 216#64 + 48#64)) = true) :
    let s1 := execute OneSite.infinityX.code s
    let s2 := execute OneSite.infinityY.code s1
    let s3 := execute zeroCode s2
    let s4 := step infinityJump s3
    (execute (ReturnLane true) s4).mem = s3.mem ∧ (execute (ReturnLane true) s4).regs.get .rax = 0#64 := by
  let x := OneSite.infinityX
  let y := OneSite.infinityY
  let s1 := execute x.code s
  let s2 := execute y.code s1
  let s3 := execute zeroCode s2
  let s4 := step infinityJump s3
  have first := one_replay_frame x base s live pc
  have pc1 : s1.rip = base + BitVec.ofNat 64 y.offset := by
    rw [first.2.2.2, pc]; simp [x, y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have second := one_replay_frame y base s1 first.2.2.1 pc1
  have pc2 : s2.rip = base + 0xe2#64 := by
    rw [second.2.2.2, pc1]; simp [y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have alive3 := zero_replay_live s2 second.2.2.1
  have pc3 : s3.rip = base + 0x112#64 := by rw [zero_replay_pc s2 second.2.2.1, pc2, BitVec.add_assoc]; rfl
  have sp3 : s3.regs.get .rsp = s.regs.get .rsp := (zero_replay_frame s2 second.2.2.1).1.trans (second.1.trans first.1)
  have dest : canonical (s3.rip + 5#64 + 0x2bc#64) = true := by
    rw [pc3]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target
  have jump := infinity_jump_effect s3 alive3 dest
  have alive4 : s4.ms = none := by dsimp only [s4]; rw [jump]; exact alive3
  have ret : canonical (s4.mem.readSize .q (s4.regs.get .rsp + 216#64 + 48#64)) = true := by
    dsimp only [s4]; rw [jump, sp3]; exact returnTarget
  have result := return_effect true s4 alive4 ret
  refine ⟨?_, result.1⟩
  rw [result.2.2.2.1]
  dsimp only [s4]
  rw [jump]

end Crypto.BlsG1Uncompress.X86_64
