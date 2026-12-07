import Proofs.Ed25519PublicKey.RISCV64ReboundCallerPrefix
import Proofs.Ed25519PublicKey.CallerGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Ed25519.PublicKey (CallerGeometry stackAllocation seedRegion)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset read8_of_cell)

private theorem seedStackGap (s : CPU)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (j : Fin 32) (base : Addr) (offset width : Nat) (fits : offset + width ≤ 1664)
    (onStack : base = (s.reg 2#5 - 1664#64) + BitVec.ofNat 64 offset) :
    width ≤ (s.reg 10#5 + BitVec.ofNat 64 j.val - base).toNat := by
  let p := s.reg 10#5 + BitVec.ofNat 64 j.val
  have source := caller_region_contains_offset _ geometry.seedValid j.val j.isLt
  by_contra! nearby
  let distance := (p - base).toNat
  have inside : offset + distance < 1664 := by
    change distance < width at nearby
    omega
  have address : (stackAllocation .rvLinux (s.reg 2#5)).base + BitVec.ofNat 64 (offset + distance) = p := by
    change (s.reg 2#5 - 1664#64) + BitVec.ofNat 64 (offset + distance) = p
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← onStack]
    exact address_reconstruct base p
  have shared := caller_region_contains_offset _ geometry.stackValid (offset + distance) inside
  rw [address] at shared
  exact geometry.stackSeed p ⟨shared, source⟩

set_option maxRecDepth 8192 in
theorem reboundExpandCall_keepsMemory (s : CPU) : (execute publicKeyExpandCall s).mem = s.mem := rfl

attribute [local irreducible] publicKeySaved in
private theorem expandCallerSave_memory (s : CPU) : (publicKeyExpandEntry s).mem = (publicKeySaved s).mem :=
  reboundExpandCall_keepsMemory (publicKeySaved s)

theorem reboundRootSaved_base (s : CPU) : savedBase s = (s.reg 2#5 - 1664#64) + 1552#64 := by
  unfold savedBase
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem reboundExpandSaved_base (s : CPU) :
    savedBase (publicKeyExpandEntry s) = (s.reg 2#5 - 1664#64) + 1248#64 := by
  unfold savedBase
  rw [reboundExpandEntry_stack, reservedStack, BitVec.sub_sub]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem reboundExpandSeedStack (s : CPU) :
    (expandSave (publicKeyExpandEntry s)).reg 2#5 = (s.reg 2#5 - 1664#64) + 1184#64 := by
  have stack (u : CPU) : (expandSave u).reg 2#5 = reservedStack u 64 := by
    unfold expandSave CPU.reg
    rw [(caller_enter_execution u 64).1]
    change (u.put 2#5 (reservedStack u 64)).reg 2#5 = _
    simp
  exact (stack _).trans (reboundExpandEntry_frame s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem reboundExpand_seedInput (s : CPU) (seed : Vector UInt8 32)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    ExpandSeedPlacement (expandSave (publicKeyExpandEntry s)) seed := by
  let entry := publicKeyExpandEntry s
  let saved := expandSave entry
  have source : saved.reg 11#5 = s.reg 10#5 := (expandSave_source entry).trans (reboundExpandEntry_seed s)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [source]
    let p := s.reg 10#5 + BitVec.ofNat 64 i.val
    have rootGap := seedStackGap s geometry i (savedBase s) 1552 104 (by decide) (reboundRootSaved_base s)
    have expansionGap := seedStackGap s geometry i (savedBase entry) 1248 104 (by decide) (reboundExpandSaved_base s)
    have before : entry.mem.cells p = s.mem.cells p := by
      rw [show entry.mem = _ from expandCallerSave_memory s,
        show (publicKeySaved s).mem = _ from (caller_enter_execution s 192).2.2]
      exact writeWords_outside _ _ _ _ _ rootGap
    have after : saved.mem.cells p = entry.mem.cells p := by
      rw [show saved.mem = _ from (caller_enter_execution entry 64).2.2]
      exact writeWords_outside _ _ _ _ _ expansionGap
    exact (read8_of_cell p (after.trans before)).trans (bytes i)
  · intro i
    rw [source]
    exact seedStackGap s geometry i (saved.reg 2#5) 1184 24 (by decide) (reboundExpandSeedStack s)
  · intro i j
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    have target : saved.reg 2#5 + 24#64 = (s.reg 2#5 - 1664#64) + 1208#64 := by
      rw [show saved.reg 2#5 = _ from reboundExpandSeedStack s, BitVec.add_assoc]
      rfl
    exact seedStackGap s geometry ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
      (saved.reg 2#5 + 24#64) 1208 32 (by decide) target

end Crypto.Ed25519.PublicKey.RISCV64
