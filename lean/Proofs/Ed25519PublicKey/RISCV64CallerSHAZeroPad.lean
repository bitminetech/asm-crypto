import Proofs.Ed25519PublicKey.RISCV64SHAZeroPadAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

set_option maxRecDepth 8192 in
theorem publicKeySHA_zeroPadMemory (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (update : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalizer : CallerText finalImage (s.pc - 2560#64) 310 s) :
    SHAZeroPadMemory (s.pc - 2560#64) (execute seedFinalPrefix
      (seedFinalizeEntered (seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s))))) := by
  let sha := expandSeedHashEntry (publicKeyExpandEntry s)
  let opened := seedFinalizeEntered (seedWrapperFinalEntry sha)
  let start := execute seedFinalPrefix opened
  let frame := s.reg 2#5 - 1664#64
  have entry := publicKeySHA_finalPrefixMemory s seed call geometry rights bytes update stackRead finalizer
  have first := seedFinalPrefix_fromMemory entry
  have view := seedFinalPrefix_effect opened entry.count
  have layout := (publicKeySHA_finalLayout s seed call geometry rights bytes).2
  have buffer : start.reg 18#5 = frame + BitVec.ofNat 64 936 :=
    view.buffer.trans layout.buffer
  have pc : start.pc = s.pc - 2560#64 + 62#64 := by
    rw [show start.pc = _ from view.pc, entry.pc, BitVec.add_assoc]
    rfl
  have even : start.pc.toNat % 2 = 0 := by
    rw [show start.pc = _ from view.pc]
    exact forwardEven opened.pc 34 entry.even (by decide)
  refine ⟨entry.text.segment first (by decide +kernel) rfl, pc, even, view.index, view.limit,
    buffer.symm ▸ call.expand.entry.stackRAM.offset (k := 936) (size := 128) (by decide) (by decide), ?_⟩
  intro j fit
  have run : start = execute (toFinalEntry ++ callerEnter 0 ++ seedFinalPrefix) s := by
    rw [execute_append, execute_append, ← finalEntry_execute]
    rfl
  rw [buffer, BitVec.add_assoc, ← BitVec.ofNat_add, show start.mem = _ from congrArg CPU.mem run,
    (execute_grants _ s _ 1).1]
  simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, frame] using
    (allPerm_true_iff _ _ _ _).mp call.expand.entry.stackWrite (936 + j) (by omega)

end Crypto.Ed25519.PublicKey.RISCV64
