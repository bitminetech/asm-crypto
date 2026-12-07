import Proofs.SHA512Blocks.X86OrdinaryUpdateRegisters
import Proofs.SHA512Blocks.X86OrdinaryUpdateImage
import Proofs.SHA512Blocks.X86WrapperPath

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (entry final)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText observedDataGrants)

private theorem directKeepsRBP (s : Cpu) (delta : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + delta) = true) :
    (step (seedCall delta) s).regs.get .rbp = s.regs.get .rbp := by
  rw [show step (seedCall delta) s = _ from Crypto.HMACSHA256.X86_64.direct_call s delta live target]
  simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]

private theorem updateArgsKeepsRBP (s : Cpu) (live : s.ms = none) :
    (run updateArgs s).regs.get .rbp = s.regs.get .rbp := by
  simp (config := {decide := true}) [updateArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q,
    Regs.get_set_ne]

set_option maxRecDepth 8192 in
theorem ordinaryUpdateOutputPointer {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).regs.get .rbp = s.regs.get .rsi := by
  have init := callerInitialized caller
  have initial := callerInitPlacement caller
  have initialized := init.saved .rbp (by decide) (by decide)
  have update := ordinaryUpdateEntry caller
  exact (ordinaryUpdatePreservesRegs caller 1).trans
    ((directKeepsRBP _ _ update.call.live update.call.canonical).trans
      ((updateArgsKeepsRBP _ init.live).trans (initialized.trans
        ((directKeepsRBP _ _ initial.call.live initial.call.canonical).trans
          (initSite_view (callerInitMemory caller)).output))))

def ordinaryLength (m : ByteList) : Val := BitVec.ofNat 64 m.bytes.size

theorem ordinaryTailLength {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : (ordinaryLength m).toNat % 128 = tailLength m := by
  rw [ordinaryLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt caller.memory.countFits]
  rfl

theorem finalArgsView (s : Cpu) (live : s.ms = none) :
    let out := run finalArgs s
    out.rip = s.rip + 6#64 ∧ out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rsp ∧ out.regs.get .rsi = s.regs.get .rbp := by
  simp (config := {decide := true}) [finalArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

structure OrdinaryFinalDispatch (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  args : WrapperAccess base rights (arbitraryUpdated s (ordinaryLength m)) finalArgs
  call : SeedCallPlacement entry base rights (arbitraryFinalSite s (ordinaryLength m)) 48 443#64
  text : loaded final (base + 496#64) (arbitraryFinalEntry s (ordinaryLength m))
  pc : (arbitraryFinalEntry s (ordinaryLength m)).rip = base + 496#64
  live : (arbitraryFinalEntry s (ordinaryLength m)).ms = none
  stack : (arbitraryFinalEntry s (ordinaryLength m)).regs.get .rsp = s.regs.get .rsp - 272#64
  context : (arbitraryFinalEntry s (ordinaryLength m)).regs.get .rdi = s.regs.get .rsp - 264#64
  output : (arbitraryFinalEntry s (ordinaryLength m)).regs.get .rsi = s.regs.get .rsi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ordinaryFinalDispatch {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    OrdinaryFinalDispatch base (logicalAuthority base s m extent) s m := by
  let root := callMemory base s extent
  let rights := logicalAuthority base s m extent
  let length := ordinaryLength m
  let updated := arbitraryUpdated s length
  let site := arbitraryFinalSite s length
  let reached := arbitraryFinalEntry s length
  have tailEq : updated = tailReturned (afterBlocks (updateEntry s)) (tailLength m) :=
    congrArg (tailReturned (afterBlocks (updateEntry s))) (ordinaryTailLength caller)
  have before := ordinaryUpdateReturn caller
  have alive : updated.ms = none := (congrArg Cpu.ms tailEq).trans before.live
  have pc : updated.rip = base + 42#64 := (congrArg Cpu.rip tailEq).trans before.pc
  have stack : updated.regs.get .rsp = s.regs.get .rsp - 264#64 :=
    (congrArg (fun u : Cpu => u.regs.get .rsp) tailEq).trans before.stack
  have output : updated.regs.get .rbp = s.regs.get .rsi :=
    (congrArg (fun u : Cpu => u.regs.get .rbp) tailEq).trans (ordinaryUpdateOutputPointer caller)
  have code : Crypto.Poly1305.X86_64.CodeAuthority entry base rights := by
    simpa only [show (BitVec.ofNat 64 0 : Val) = 0#64 from rfl, BitVec.add_zero] using
      codeAuthority caller entry 0 (by decide +kernel)
  have finalCode := codeAuthority caller final 496 (by decide +kernel)
  have byte (p : Val) (h : root.image.Contains p) : updated.mem.read p = s.mem.read p :=
    (congrArg (fun u : Cpu => u.mem.read p) tailEq).trans (ordinaryUpdateImageByte caller p h)
  have keep {img : List (Array UInt8)} {loc : Val} (auth : Crypto.Poly1305.X86_64.CodeAuthority img loc rights)
      (text : loaded img loc s) : loaded img loc updated := fun i fit =>
    (congrArg UInt8.ofBitVec (byte _ (auth.code i fit).2)).trans (text i fit)
  have stage := finalArgsView updated alive
  have grant : observedDataGrants rights finalArgs updated :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have args : WrapperAccess base rights updated finalArgs :=
    fragmentPlacement_fromText (show checkedFragment seedDecode entry 42 finalArgs = true by decide +kernel)
      pc (keep code caller.image.wrapper) code grant stage.2.1
  have atSite : site.rip = base + 48#64 := by
    rw [show site.rip = _ from stage.1, pc, BitVec.add_assoc]
    rfl
  have siteSP : site.regs.get .rsp = s.regs.get .rsp - 264#64 := stage.2.2.2.1.trans stack
  have linkAt : site.regs.get .rsp - 8#64 = root.frame.base + 760#64 := by
    rw [siteSP, BitVec.sub_sub]
    exact callerFrameAddress s 272 (by decide)
  have target : site.rip + 5#64 + 443#64 = base + 496#64 := by
    rw [atSite, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have call : SeedCallPlacement entry base rights site 48 443#64 := by
    refine ⟨atSite, fragment_keepsOtherText args code (keep code caller.image.wrapper), stage.2.1, ⟨?_, ?_⟩, ?_⟩
    · rintro p ⟨j, fit, eq⟩
      change j < 5 at fit
      subst p
      rw [atSite, BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
      have size : 53 ≤ Crypto.Keccak256.byteLength entry := by decide +kernel
      exact code.code (48 + j) (by omega)
    · intro a member p hit
      rw [seedCallAccess, List.mem_singleton] at member
      subst a
      obtain ⟨j, hj, eq⟩ := hit
      change j < 8 at hj
      subst p
      rw [linkAt, BitVec.add_assoc, ← show BitVec.ofNat 64 760 = 760#64 from rfl, ← BitVec.ofNat_add]
      have inside := caller_region_contains_offset _ caller.memory.frameValid (760 + j) (by change 760 + j < 1032; omega)
      exact ⟨caller.canonical _ (.inr (.inr inside)), .inr inside⟩
    · rw [target]
      exact caller.canonical _ (.inl (.inl (.inr (imageOffset caller 496 (by decide)))))
  have calls := call_operands site 443#64 call.live call.canonical
  have observed := seedCall_replays entry base rights site 48 443#64 (by decide) wrapperDispatches.2.2 call
  have finalText : loaded final (base + 496#64) reached :=
    directKeepsText (decoder := seedDecode) call finalCode
      (fragment_keepsOtherText args finalCode (keep finalCode caller.image.finish))
  refine ⟨args, call, finalText, observed.pc.trans target, observed.live, ?_,
    calls.1.trans (stage.2.2.2.2.1.trans stack), calls.2.1.trans (stage.2.2.2.2.2.trans output)⟩
  rw [show reached.regs.get .rsp = _ from observed.stack, siteSP, BitVec.sub_sub]
  rfl

end Crypto.SHA512Blocks.X86_64.Caller
