import Proofs.Ed25519PublicKey.X86CallerSHARounds

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step return_run)

structure SHACompressorCloseMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 1094#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  count : s.mem.readSize .q (s.regs.get .rsp + 640#64) = 1#64
  countRead : ∀ j < 8, canonical (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j)
  countWrite : ∀ j < 8, canonical (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedSHACompressorClose_fromMemory {base auth s} (entry : SHACompressorCloseMemory base auth s) :
    FragmentPlacement base auth s blockLoopEndCode ∧ loaded blockImage base (run blockLoopEndCode s) := by
  let advanced := advanceSource s
  let dec : Instr := ⟨.un .dec .q (.mem blockCountSlot), 8⟩
  let events : List DataAccess := [⟨false, s.regs.get .rsp + 640#64, 8⟩, ⟨true, s.regs.get .rsp + 640#64, 8⟩]
  have raw : Crypto.BlsFpNeg.X86_64.localAccesses advanced dec = some events := by
    simp [advanced, dec, events, advanceSource, blockCountSlot, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne]
  have grants : observedDataGrants auth blockLoopEndCode s := by
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [advanceSource_effect s entry.live]
    refine ⟨⟨events, raw, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
    intro a member p hp
    simp only [events, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨j, fit, addr⟩ := hp
    subst p
    rcases member with rfl | rfl
    · exact entry.countRead j fit
    · exact entry.countWrite j fit
  have view := blockStop_effect s entry.live entry.count
  have access : MachineSeedAccess decodeChunk blockImage base auth s blockLoopEndCode :=
    fragmentPlacement_fromText (off := 1094) (by decide +kernel) entry.pc entry.text entry.code grants view.live
  exact ⟨compressorFragment access, fragment_keepsText access entry.code entry.text⟩

structure SHACompressorReturnMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 1112#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 648#64 + 48#64)) = true
  stack : ∀ j < 56, canonical (s.regs.get .rsp + 648#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 648#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedSHACompressorReturn_fromMemory {base auth s} (entry : SHACompressorReturnMemory base auth s) :
    FragmentPlacement base auth s blockRestoreCode := by
  have grants : observedDataGrants auth blockRestoreCode s := by
    change observedDataGrants auth (returnCode 648#64 7) s
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step s 648#64 7 entry.live]
    apply popAccesses (s := releaseFrame s 648#64 7) returnSlots entry.live
      (by intro slot h; simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h;
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have sp : (releaseFrame s 648#64 7).regs.get .rsp = s.regs.get .rsp + 648#64 := by
      simp only [releaseFrame, Regs.get_set_same]
    rw [sp]
    exact entry.stack j fit
  have live : (run blockRestoreCode s).ms = none :=
    (congrArg Cpu.ms (return_run s 648#64 7 entry.live entry.link)).trans
      ((restored_live s 648#64 7).trans entry.live)
  exact compressorFragment (fragmentPlacement_fromText (off := 1112) (by decide +kernel)
    entry.pc entry.text entry.code grants live)

end Crypto.Ed25519.PublicKey.X86_64
