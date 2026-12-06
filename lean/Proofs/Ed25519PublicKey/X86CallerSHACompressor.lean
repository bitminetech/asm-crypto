import Proofs.Ed25519PublicKey.X86SHACompressorArgs
import Proofs.SHA512Block.X86SeedFinal

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority entered_caller_state caller_enter_execution)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure SHAFinalCompressorDispatch (base : Val) (auth : Authority) (s : Cpu) : Prop where
  prelude : SeedFinalPreludePlacement base auth s
  call : SeedCallPlacement finalImage base auth (finalCallSite s) 151 116#64
  stack : (finalCallSite s).regs.get .rsp = s.regs.get .rsp - 56#64
  link : (finalBlockEntry s).mem.readSize .q ((finalBlockEntry s).regs.get .rsp) = base + 156#64
  pc : (finalBlockEntry s).rip = base + 272#64
  context : (finalBlockEntry s).regs.get .rdi = s.regs.get .rdi
  buffer : (finalBlockEntry s).regs.get .rsi = s.regs.get .rdi + 72#64
  blocks : (finalBlockEntry s).regs.get .rdx = 1#64
  live : (finalBlockEntry s).ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem seedSHACompressorDispatch {base auth s seed} (entry : CallerSHAZeroPad base auth s seed)
    (slot : ∀ j < 8, canonical (s.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) = true ∧
      auth.writable (s.regs.get .rsp - 64#64 + BitVec.ofNat 64 j))
    (target : canonical (base + 272#64) = true) :
    SHAFinalCompressorDispatch base auth s := by
  let marked := finalMarked s
  let cleared := finalPadded s
  let choose := finalSkipped s
  let length := finalLength s
  let site := finalCallSite s
  have saved := seedFinal_saveFromMemory entry.marker.before
  have marker := seedFinalMarker_fromMemory entry.marker.ready
  have clear := finalZero_fromMemory entry.zeroes
  have exit := seedSHAFinalPaddingExit entry
  have guard := seedSHAFinalGuard_fromMemory exit
  have size := seedSHAFinalLength_fromMemory exit
  have args := seedSHACompressorArgs_fromMemory exit
  have prelude : SeedFinalPreludePlacement base auth s := ⟨saved, marker, clear, guard, size, args⟩
  have g := shaFinalBlockGuard_effect cleared exit.live exit.count (by
    rw [show cleared.rip = _ from exit.pc, BitVec.add_assoc]
    exact (exit.code.code 109 (by decide +kernel)).1)
  have count : choose.mem.readSize .q (choose.regs.get .rbx + 64#64) = 32#64 := by
    rw [show choose.mem = _ from g.memory, show choose.regs = _ from g.registers,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
    exact exit.count
  have encoded := finalLengthRead_effect choose g.live count
  have stored := finalLengthStore_effect (finalLengthReady choose) encoded.live
  have split : length = finalLengthDone choose := by
    unfold length finalLength finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  have live : length.ms = none := by rw [split]; exact stored.live
  have cursor : choose.rip = base + 109#64 := by
    rw [show choose.rip = _ from g.pc, show cleared.rip = _ from exit.pc, BitVec.add_assoc]
    rfl
  have core := shaCompressorArgs_effect length live
  have pc : site.rip = base + 151#64 := by
    rw [show site.rip = _ from core.pc, split, show (finalLengthDone choose).rip = _ from stored.pc,
      encoded.pc, cursor]
    simp only [BitVec.add_assoc]
    rfl
  have stack : site.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [show site.regs.get .rsp = _ from core.stack, split, finalLength_keepsReg choose g.live count _ (by decide) (by decide),
      show choose.regs = _ from g.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
    refine (zeroFinished_keepsReg marked entry.zeroes.input .rsp (by decide)).trans (entry.view.stack.trans ?_)
    rw [show finalSaved s = _ from caller_enter_execution s 8#64 4 entry.marker.before.live,
      (entered_caller_state s 8#64 4).2.2.1, Regs.get_set_same,
      Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub]
    rfl
  have text := fragment_keepsText args exit.code
    (fragment_keepsText size exit.code (fragment_keepsText guard exit.code exit.text))
  have call : SeedCallPlacement finalImage base auth site 151 116#64 := by
    refine ⟨pc, text, core.live, ⟨?_, ?_⟩, ?_⟩
    · rintro p ⟨j, fit, eq⟩
      change j < 5 at fit
      subst p
      change canonical (site.rip + BitVec.ofNat 64 j) = true ∧ auth.executable _
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact exit.code.code _ (by
        have extent : 156 ≤ Crypto.Keccak256.byteLength finalImage := by decide +kernel
        omega)
    · intro a aa p hp
      unfold seedCallAccess at aa
      rw [List.mem_singleton] at aa
      subst a
      obtain ⟨j, fit, eq⟩ := hp
      change j < 8 at fit
      subst p
      change canonical (site.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ auth.writable _
      rw [stack, BitVec.sub_sub]
      exact slot _ fit
    · rw [pc]
      simp only [BitVec.add_assoc]
      exact target
  have linked := seedCall_replays finalImage base auth site 151 116#64 (by decide) wrapper_calls.2.2.2 call
  have result (r : GPR) (other : GPR.rsp ≠ r) :
      (finalBlockEntry s).regs.get r = site.regs.get r := by
    have callStep := Crypto.HMACSHA256.X86_64.direct_call site 116#64 call.live call.canonical
    rw [show finalBlockEntry s = _ from callStep]
    simp [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne, other]
  have initialCtx : (finalSaved s).regs.get .rdi = s.regs.get .rdi := by
    rw [show finalSaved s = _ from caller_enter_execution s 8#64 4 entry.marker.before.live,
      (entered_caller_state s 8#64 4).2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have register (r : GPR) (notLo : r ≠ .rax) (notHi : r ≠ .rdx) (notCtrl : .rcx ≠ r) :
      length.regs.get r = marked.regs.get r := by
    rw [split, finalLength_keepsReg choose g.live count _ notLo notHi,
      show choose.regs = _ from g.registers, Regs.get_set_ne _ _ _ _ notCtrl]
    exact zeroFinished_keepsReg marked entry.zeroes.input r (Ne.symm notCtrl)
  refine ⟨prelude, call, stack, ?_, ?_, ?_, ?_, ?_, linked.live⟩
  · rw [show (finalBlockEntry s).mem.readSize .q ((finalBlockEntry s).regs.get .rsp) = _ from linked.returnWord,
      pc, BitVec.add_assoc]
    rfl
  · rw [show (finalBlockEntry s).rip = _ from linked.pc, pc]
    simp only [BitVec.add_assoc]
    rfl
  · exact (result .rdi (by decide)).trans
      (core.context.trans ((register .rbx (by decide) (by decide) (by decide)).trans (entry.view.ctx.trans initialCtx)))
  · exact (result .rsi (by decide)).trans
      (core.buffer.trans ((register .r12 (by decide) (by decide) (by decide)).trans
        (entry.view.buffer.trans (congrArg (· + 72#64) initialCtx))))
  · exact (result .rdx (by decide)).trans core.blocks

end Crypto.Ed25519.PublicKey.X86_64
