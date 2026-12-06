import Proofs.Ed25519PublicKey.RISCV64CallerSHAFinalLayout
import Proofs.SHA512Block.RISCV64SeedWrapperSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 8192 in
theorem CallerText.segment {image fragment : List (Array UInt8)} {base : Addr} {extent : Nat}
    {s out : CPU} {ops : List Op}
    (text : CallerText image base extent s) (segment : SegmentAccess fragment ops s out)
    (decode : checkFragment fragment 0 ops = true) (result : out = execute ops s) :
    CallerText image base extent out := by
  obtain ⟨_, ran⟩ := fragment_replay decode (by simp) segment.imageBytes segment.executable segment.grants
  exact result.symm ▸ text.replay ran

set_option maxRecDepth 8192 in
theorem seedWrapperInit_keepsText {image : List (Array UInt8)} {base : Addr} {extent : Nat} {s : CPU}
    (init : SeedWrapperInitialization s) (text : CallerText image base extent s) :
    CallerText image base extent (seedWrapperInitReturn s) := by
  have saved := text.segment init.save (by decide +kernel) rfl
  have args := saved.segment init.args (by decide +kernel) rfl
  exact args.segment init.leaf (by decide +kernel) rfl

private theorem wrapParts :
    (Crypto.SHA512SeedImage.RISCV64.entry.take 18) ++ seedWrapperUpdateImage ++
      (Crypto.SHA512SeedImage.RISCV64.entry.drop 21) = Crypto.SHA512SeedImage.RISCV64.entry := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem seedWrapperUpdateArgs_fromText (s : CPU) (init : SeedWrapperInitialization s)
    (text : CallerText Crypto.SHA512SeedImage.RISCV64.entry s.pc 88 s)
    (even : s.pc.toNat % 2 = 0) :
    SegmentAccess seedWrapperUpdateImage seedWrapperUpdate (seedWrapperInitReturn s) (seedWrapperUpdateEntry s) := by
  let ready := seedWrapperInitReturn s
  let image := Crypto.SHA512SeedImage.RISCV64.entry
  let pre := image.take 18
  let post := image.drop 21
  have rich := seedWrapperInit_keepsText init text
  have addr : ready.pc = s.pc + 38#64 := by
    rw [show ready.pc = _ from (seedInitCall_result _ init.data).returns,
      seedWrapperInitEntry, (seedWrapperInit_effect _).1.ra, seedWrapperEntered,
      (caller_enter_execution s 208).2.1, BitVec.add_assoc]
    rfl
  have pcEven : ready.pc.toNat % 2 = 0 := by
    rw [addr, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, even]
    decide
  have noData : dataEvents seedWrapperUpdate ready = [] := rfl
  exact segmentFromLoadedText s.pc pre seedWrapperUpdateImage post seedWrapperUpdate
    addr pcEven (by rw [wrapParts]; exact rich.loaded) 88 rich.ram rich.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel)
    (by rw [noData]; simp) (by rw [noData]; simp)

end Crypto.Ed25519.PublicKey.RISCV64
