import Proofs.Ed25519Expand.X86PrefixAdmission
import Proofs.Ed25519PublicKey.X86ExpandPrune
import Proofs.Ed25519PublicKey.X86SharedSHAFragment

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Baseline Crypto.Ed25519.PublicKey.X86_64
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step return_run)
open Crypto.X86_64.FieldReplay (loaded)

structure ExpandClampMemory (windows : LinkProfile) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded (expandImage windows) base s
  code : CodeAuthority (expandImage windows) base auth
  pc : s.rip = base + 89#64
  live : s.ms = none
  readable : ∀ j, j = 0 ∨ j = 31 → canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rbx + BitVec.ofNat 64 j)
  writable : ∀ j < 32, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rbx + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem expandClamp_fromMemory {windows base auth s} (entry : ExpandClampMemory windows base auth s) :
    ExpandAccess windows base auth s expandClamp := by
  have permitted : observedDataGrants auth expandClamp s := by
    apply fragmentDataGrants_fromObservations
    · intro instr member u
      simp only [expandClamp, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl <;> rfl
    · intro event seen a present p contains
      have access : a ∈ (blockObservation expandClamp s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, seen, present⟩
      rw [clamp_observed s entry.live] at access
      simp only [clampEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.mem_nil_iff, or_false] at access
      obtain ⟨j, fit, addr⟩ := contains
      subst p
      rcases access with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals change j < 1 at fit
      all_goals have first : j = 0 := by omega
      all_goals subst j
      all_goals simp only [BitVec.add_zero]
      · simpa only [BitVec.add_zero] using entry.readable 0 (.inl rfl)
      · simpa only [BitVec.add_zero] using entry.writable 0 (by decide)
      · exact entry.readable 31 (.inr rfl)
      · exact entry.writable 31 (by decide)
      · exact entry.readable 31 (.inr rfl)
      · exact entry.writable 31 (by decide)
  exact fragmentPlacement_fromText (off := 89) (by cases windows <;> decide +kernel)
    entry.pc entry.text entry.code permitted (clamp_effect s entry.live).live

structure ExpandReturnMemory (windows : LinkProfile) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded (expandImage windows) base s
  code : CodeAuthority (expandImage windows) base auth
  pc : s.rip = base + 100#64
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 72#64 + 48#64)) = true
  stack : ∀ j < 56, canonical (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem expandReturn_fromMemory {windows base auth s} (entry : ExpandReturnMemory windows base auth s) :
    ExpandAccess windows base auth s expandRestore := by
  have grants : observedDataGrants auth expandRestore s := by
    change observedDataGrants auth (returnCode 72#64 4) s
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step s 72#64 4 entry.live]
    apply popAccesses (s := releaseFrame s 72#64 4) returnSlots entry.live
      (by intro slot h; simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h;
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have sp : (releaseFrame s 72#64 4).regs.get .rsp = s.regs.get .rsp + 72#64 := by
      simp only [releaseFrame, Regs.get_set_same]
    rw [sp]
    exact entry.stack j fit
  have done : (run expandRestore s).ms = none :=
    (congrArg Cpu.ms (return_run s 72#64 4 entry.live entry.link)).trans
      ((Crypto.HMACSHA256.X86_64.restored_live s 72#64 4).trans entry.live)
  exact fragmentPlacement_fromText (off := 100) (by cases windows <;> decide +kernel)
    entry.pc entry.text entry.code grants done

end Crypto.Ed25519.Expand.X86_64
