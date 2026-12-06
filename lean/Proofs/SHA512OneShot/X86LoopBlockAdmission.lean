import Proofs.SHA512OneShot.X86CompressionAdmission
import Proofs.SHA512OneShot.X86CallerUpdateFrontTrace
import Proofs.SHA512OneShot.X86CallerBlockOperand

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants fragmentPlacement_fromText fragment_keepsText compressorFragment)

structure LoopLatchMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 1094#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  running : (run blockLoopEndCode s).ms = none
  countRead : ∀ j < 8, canonical (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j)
  countWrite : ∀ j < 8, canonical (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp + 640#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem loopLatch_fromMemory {base auth s} (entry : LoopLatchMemory base auth s) :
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
  have access : MachineSeedAccess decodeChunk blockImage base auth s blockLoopEndCode :=
    fragmentPlacement_fromText (off := 1094) (by decide +kernel) entry.pc entry.text entry.code grants entry.running
  exact ⟨compressorFragment access, fragment_keepsText access entry.code entry.text⟩

private theorem prepShape {s : Cpu} (alive : s.ms = none) :
    (preparedBlock s).mem = s.mem ∧ (preparedBlock s).ms = none ∧ (preparedBlock s).rip = s.rip + 2#64 ∧
      (preparedBlock s).regs.get .rsp = s.regs.get .rsp ∧ (preparedBlock s).regs.get .rsi = s.regs.get .rsi ∧
      (preparedBlock s).regs.get .rdi = s.regs.get .rdi := by
  rw [setup_effect s alive]
  refine ⟨rfl, alive, rfl, ?_, ?_, ?_⟩ <;> rw [Regs.get_set_ne _ _ _ _ (by decide)]

theorem blockImage_read {base s m extent auth} (call : CallerEntry base s m extent auth)
    (off j : Nat) (inside : 672 + off + j < 2512) :
    canonical (base + 672#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).readable (base + 672#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  let p := base + 672#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j
  have img : (callMemory base s extent).image.Contains p := by
    unfold p
    rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 672 = 672#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.memory.imageValid _ (by change 672 + (off + j) < 2512; omega)
  exact ⟨call.canonical p (.inl (.inl (.inr img))), .inl (.inr (.inr (.inr img)))⟩

theorem frameByte_read {base s m extent auth} (call : CallerEntry base s m extent auth)
    (back j : Nat) (wide : back ≤ 1032) (small : j < back) :
    canonical (s.regs.get .rsp - BitVec.ofNat 64 back + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).readable (s.regs.get .rsp - BitVec.ofNat 64 back + BitVec.ofNat 64 j) := by
  have hit := callerFrameAt call back j wide small
  exact ⟨call.canonical _ (.inr (.inr hit)), .inl (.inr (.inr (.inl hit)))⟩

theorem frameByte_write {base s m extent auth} (call : CallerEntry base s m extent auth)
    (back j : Nat) (wide : back ≤ 1032) (small : j < back) :
    canonical (s.regs.get .rsp - BitVec.ofNat 64 back + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).writable (s.regs.get .rsp - BitVec.ofNat 64 back + BitVec.ofNat 64 j) := by
  have hit := callerFrameAt call back j wide small
  exact ⟨call.canonical _ (.inr (.inr hit)), .inr hit⟩

private theorem blockSetup_access {base auth s} (site : s.rip = base + 34#64) (live : s.ms = none)
    (permissions : CodeAuthority blockImage base auth) (text : loaded blockImage base s) :
    FragmentPlacement base auth s loopSetup :=
  compressorFragment (fragmentPlacement_fromText (off := 34) (by decide +kernel) site text permissions
    ⟨⟨[], rfl, by simp⟩, trivial⟩ (prepShape live).2.1)

set_option maxRecDepth 8192 in
noncomputable def blockPlacement {base s m extent auth t block} (call : CallerEntry base s m extent auth)
    (operand : BlockOperand t block) (remaining : Val)
    (word : t.mem.readSize .q (frameCount t) = remaining + 1#64)
    (pc : t.rip = base + 706#64) (live : t.ms = none)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 1032#64)
    (hash : t.regs.get .rdi = s.regs.get .rsp - 264#64)
    (code : loaded blockImage (base + 672#64) t)
    (read : ∀ j < 128, canonical (t.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).readable (t.regs.get .rsi + BitVec.ofNat 64 j)) :
    LoopBlockPlacement (base + 672#64) (logicalAuthority base s m extent) t := by
  let u := preparedBlock t
  let done := compressorDigest u
  have shape := prepShape live
  have rules := codeAuthority call blockImage 672 (by decide +kernel)
  have place : t.rip = base + 672#64 + 34#64 := by rw [BitVec.add_assoc]; exact pc
  have setup := blockSetup_access place live rules code
  have here : u.rip = base + 672#64 + 36#64 := by
    rw [show u.rip = _ from shape.2.2.1, place, BitVec.add_assoc]
    rfl
  have ptr : u.regs.get .rsp = s.regs.get .rsp - 1032#64 := shape.2.2.2.1.trans stack
  have ctx : u.regs.get .rdi = s.regs.get .rsp - 264#64 := shape.2.2.2.2.2.trans hash
  have access : CompressionAdmission (base + 672#64) (logicalAuthority base s m extent) u := by
    refine ⟨⟨here, ?_, rules, operand.compressor.input, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro j inside
      change UInt8.ofBitVec (u.mem.read _) = _
      rw [show u.mem = _ from shape.1]
      exact code j inside
    · intro j fit
      rw [show u.regs.get .rsi = _ from shape.2.2.2.2.1]
      exact read j fit
    · intro j fit
      rw [ptr]
      exact frameByte_write call 1032 j (by decide) (by omega)
    · intro j fit
      rw [ptr]
      exact frameByte_read call 1032 j (by decide) (by omega)
    · intro j fit
      rw [ptr]
      exact frameByte_write call 1032 j (by decide) (by omega)
    · intro j fit
      rw [ctx]
      exact frameByte_read call 264 j (by decide) (by omega)
    · intro j fit
      rw [ctx]
      exact frameByte_write call 264 j (by decide) (by omega)
    · intro j fit
      exact blockImage_read call 1136 j (by omega)
  have core := compressionAdmission access
  have result := compressorDigest_progress u operand.compressor
  have last : done.rip = base + 672#64 + 1094#64 := by
    rw [show done.rip = _ from result.pc, here, BitVec.add_assoc]
    rfl
  have holdStack : done.regs.get .rsp = s.regs.get .rsp - 1032#64 := result.stack.trans ptr
  have countAddr : done.regs.get .rsp + 640#64 = s.regs.get .rsp - 392#64 := by
    rw [holdStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have latch := runBlock_hash t block operand remaining live word
  have tail : LoopLatchMemory (base + 672#64) (logicalAuthority base s m extent) done :=
    ⟨last, core.text, rules, result.live, latch.live,
      fun j fit => by rw [countAddr]; exact frameByte_read call 392 j (by decide) (by omega),
      fun j fit => by rw [countAddr]; exact frameByte_write call 392 j (by decide) (by omega)⟩
  exact ⟨setup, core.placement, (loopLatch_fromMemory tail).1⟩

end Crypto.SHA512OneShot.X86_64
