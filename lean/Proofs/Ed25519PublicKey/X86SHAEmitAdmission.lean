import Proofs.Ed25519PublicKey.X86CallerSHASeedHash
import Proofs.Ed25519PublicKey.X86SHACompressorRegisters
import Proofs.SHA512Block.X86SeedDigestReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Reference.SHA512Block (hashSeed)

set_option maxHeartbeats 1200000 in
private theorem shaFinalArgs_keepsPointer (s : Cpu) (live : s.ms = none) (r : GPR)
    (notFirst : GPR.rdi ≠ r) (notSecond : GPR.rsi ≠ r) (notCount : GPR.rdx ≠ r) :
    (run finalCompressArgs s).regs.get r = s.regs.get r := by
  simp only [finalCompressArgs, run, List.foldl_cons, List.foldl_nil]
  change (step ⟨.mov .d (.reg .rdx) (.imm 1#64), 5⟩
    (step (Crypto.Poly1305.X86_64.move .rsi .r12) (step (Crypto.Poly1305.X86_64.move .rdi .rbx) s))).regs.get r = _
  rw [Crypto.Poly1305.X86_64.move_effect _ .rdi .rbx live,
    Crypto.Poly1305.X86_64.move_effect _ .rsi .r12 (by exact live)]
  simp (config := {decide := true}) [step, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.getReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, Size.mask,
    Regs.get_set_ne, live, notFirst, notSecond, notCount]

set_option maxRecDepth 8192 in
private theorem shaFinalBlock_keepsPointer {base auth s seed} (entry : CallerSHAZeroPad base auth s seed)
    (dispatch : SHAFinalCompressorDispatch base auth s) (r : GPR)
    (free : r = .rbx ∨ r = .rbp) :
    (finalBlockEntry s).regs.get r = (finalMarked s).regs.get r := by
  have notControl : GPR.rcx ≠ r := by rcases free with rfl | rfl <;> decide
  have notLo : r ≠ .rax := by rcases free with rfl | rfl <;> decide
  have notHi : r ≠ .rdx := by rcases free with rfl | rfl <;> decide
  let cleared := finalPadded s
  let skipped := finalSkipped s
  have cursor := seedSHAFinalPaddingExit entry
  have target : canonical (cleared.rip + 50#64) = true := by
    rw [show cleared.rip = _ from cursor.pc, BitVec.add_assoc]
    exact (cursor.code.code 109 (by decide +kernel)).1
  have guard := shaFinalBlockGuard_effect cleared cursor.live cursor.count target
  have count : skipped.mem.readSize .q (skipped.regs.get .rbx + 64#64) = 32#64 := by
    rw [show skipped.mem = _ from guard.memory, show skipped.regs = _ from guard.registers,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
    exact cursor.count
  have lengthShape : finalLength s = finalLengthDone skipped := by
    unfold finalLength finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  have bits := finalLengthRead_effect skipped guard.live count
  have lengthLive : (finalLength s).ms = none := by
    rw [lengthShape]
    exact (finalLengthStore_effect (finalLengthReady skipped) bits.live).live
  have lengthReg : (finalLength s).regs.get r = (finalMarked s).regs.get r := by
    rw [lengthShape, finalLength_keepsReg skipped guard.live count r notLo notHi,
      show skipped.regs = _ from guard.registers, Regs.get_set_ne _ _ _ _ notControl]
    exact zeroFinished_keepsReg (finalMarked s) entry.zeroes.input r (Ne.symm notControl)
  have changes : (finalCallSite s).regs.get r = (finalLength s).regs.get r :=
    shaFinalArgs_keepsPointer _ lengthLive r
      (by rcases free with rfl | rfl <;> decide) (by rcases free with rfl | rfl <;> decide) (Ne.symm notHi)
  have rspOther : GPR.rsp ≠ r := by rcases free with rfl | rfl <;> decide
  rw [show finalBlockEntry s = _ from direct_call (finalCallSite s) 116#64 dispatch.call.live dispatch.call.canonical]
  change (Cpu.push (finalCallSite s) .q ((finalCallSite s).rip + 5#64)).regs.get r = _
  rw [show (Cpu.push (finalCallSite s) .q ((finalCallSite s).rip + 5#64)).regs.get r =
    (finalCallSite s).regs.get r from by simp [Cpu.push, Cpu.setReg, Regs.get_set_ne, rspOther]]
  exact changes.trans lengthReg

set_option maxRecDepth 8192 in
theorem seedSHAFinalEmit_registers {base auth s seed}
    (entry : CallerSHAZeroPad base auth s seed) (dispatch : SHAFinalCompressorDispatch base auth s)
    (data : OneBlockData (finalBlockEntry s))
    (ctx : s.regs.get .rdi = s.regs.get .rsp + 8#64)
    (stack : (finalBlockEntry s).regs.get .rsp = s.regs.get .rsp - 64#64) :
    (finalCompressed s).regs.get .rbx = s.regs.get .rdi ∧
    (finalCompressed s).regs.get .rbp = s.regs.get .rsi ∧
    (finalCompressed s).regs.get .rsp = s.regs.get .rsp - 56#64 ∧ (finalCompressed s).ms = none := by
  let block := finalBlockEntry s
  have hash : (blockPrepared block).regs.get .rdi = block.regs.get .rsp + 72#64 := by
    rw [(blockPrepared_effect block dispatch.blocks dispatch.live).hash, dispatch.context,
      show block.regs.get .rsp = _ from stack, ctx, BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc]
    rfl
  let result := oneBlock_result block data
  have saveState := caller_enter_execution s 8#64 4 entry.marker.before.live
  have unchanged (r : GPR) (notStack : GPR.rsp ≠ r) : (finalSaved s).regs.get r = s.regs.get r := by
    rw [show finalSaved s = _ from saveState, (entered_caller_state s 8#64 4).2.2.1]
    exact Regs.get_set_ne _ _ _ _ notStack
  refine ⟨(blockReturned_savedReg block data hash ⟨0, by decide⟩).trans
      ((shaFinalBlock_keepsPointer entry dispatch .rbx (.inl rfl)).trans (entry.view.ctx.trans (unchanged _ (by decide)))),
    (blockReturned_savedReg block data hash ⟨1, by decide⟩).trans
      ((shaFinalBlock_keepsPointer entry dispatch .rbp (.inr rfl)).trans (entry.view.outPtr.trans (unchanged _ (by decide)))),
    ?_, result.live⟩
  have adjust (sp : Val) : sp - 64#64 + 8#64 = sp - 56#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact result.stack.trans ((congrArg (· + 8#64) stack).trans (adjust (s.regs.get .rsp)))

structure SHAEmitMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 156#64
  live : s.ms = none
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  source : ∀ j < 64, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rbx + BitVec.ofNat 64 j)
  target : ∀ j < 64, canonical (s.regs.get .rbp + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rbp + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedSHAEmit_fromMemory {base auth s} (entry : SHAEmitMemory base auth s) :
    FinalAccess base auth s finalEmitCode := by
  have data : observedDataGrants auth finalEmitCode s := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      rw [finalEmitCode] at member
      obtain ⟨j, _, instr⟩ := List.mem_flatMap.mp member
      simp only [finalDigestWord, List.mem_cons, List.mem_nil_iff, or_false] at instr
      rcases instr with rfl | rfl | rfl <;> rfl
    · intro e observed a emitted p touched
      have present : a ∈ (blockObservation finalEmitCode s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨e, observed, emitted⟩
      obtain ⟨i, fit, read | write⟩ := finalEmit_data s entry.live a present
      · rw [read] at touched
        obtain ⟨j, span, rfl⟩ := touched
        rw [read]
        change j < 8 at span
        change canonical (digestAddress s i + BitVec.ofNat 64 j) = true ∧
          auth.readable (digestAddress s i + BitVec.ofNat 64 j)
        rw [digestAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.source _ (by omega)
      · rw [write] at touched
        obtain ⟨j, span, rfl⟩ := touched
        rw [write]
        change j < 8 at span
        change canonical (digestTarget s i + BitVec.ofNat 64 j) = true ∧
          auth.writable (digestTarget s i + BitVec.ofNat 64 j)
        rw [digestTarget, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.target _ (by omega)
  exact fragmentPlacement_fromText (off := 156) (by decide +kernel) entry.pc entry.text entry.code data
    (finalEmit_live s entry.live)

end Crypto.Ed25519.PublicKey.X86_64
