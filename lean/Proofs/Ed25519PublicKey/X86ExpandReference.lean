import Proofs.Ed25519PublicKey.X86ExpandReplay
import Proofs.Ed25519PublicKey.X86ExpandPrune
import Proofs.SHA512Block.X86SeedWrapperReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.SHA512Block.X86_64 (SeedWrapperData seedWrapper_reference)
open Crypto.Reference.SHA512Block (hashSeed)

private theorem returnMemory (s : Cpu) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + 72#64 + 48#64)) = true) :
    (run expandRestore s).mem = s.mem := by
  have restored : run expandRestore s = restoredState s 72#64 4 := caller_leave_execution s 72#64 4 live link
  exact (congrArg Cpu.mem restored).trans (restored_stack_and_link s 72#64 4).2.2

structure ExpandData (windows : Bool) (s : Cpu) (seed : Vector UInt8 32) : Prop where
  hash : SeedWrapperData (expandSHAEntry windows s) seed
  hasOutput : (expandSHAEntry windows s).regs.get .rsi = s.regs.get .rdi
  clampOutput : clampOutput (expandDigest windows s) = s.regs.get .rdi
  active : (expandDigest windows s).ms = none
  returnCanonical : canonical ((expandClamped windows s).mem.readSize .q ((expandClamped windows s).regs.get .rsp + 72#64 + 48#64)) = true

attribute [local irreducible] run expandSHAEntry Crypto.SHA512Block.X86_64.wrapperReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem expand_reference (windows : Bool) (base : Val) (authority : Authority) (s : Cpu) (seed : Vector UInt8 32)
    (place : ExpandPlacement windows base authority s) (data : ExpandData windows s seed) (i : Fin 32) :
    (expandReturned windows s).mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) =
      (Crypto.Ed25519.PublicKey.prunedBytes (hashSeed seed))[i.val].toBitVec := by
  have hash (j : Fin 64) :
      (expandDigest windows s).mem.read (clampOutput (expandDigest windows s) + BitVec.ofNat 64 j.val) =
      (hashSeed seed)[j.val].toBitVec := by
    rw [data.clampOutput, ← data.hasOutput]
    exact seedWrapper_reference (base + hashOffset windows) authority (expandSHAEntry windows s) seed place.wrapper data.hash j
  have clamp := clamp_effect (expandDigest windows s) data.active
  have final : (expandReturned windows s).mem = (expandClamped windows s).mem :=
    returnMemory (expandClamped windows s) clamp.live data.returnCanonical
  rw [final, ← data.clampOutput]
  exact clamp_reference (expandDigest windows s) data.active (hashSeed seed) hash i

end Crypto.Ed25519.PublicKey.X86_64
