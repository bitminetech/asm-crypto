import Proofs.SHA512Block.ARM64SeedUpdateReplay
import Proofs.SHA512OneShot.ARM64TailCopy
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.SHA512OneShot.ARM64

open Crypto.SHA512Block.ARM64 (SeedRoutine seedCopyTest seedCopyByte seedCopyTest_effect seedCopy_decodes)

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_sub)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine_permitted fragment_replay)
open Crypto.Reference.SHA512Block (Word)

private theorem copyTest_observed (s : Arm64.State) :
    decodedEvents seedCopyTest s =
      [⟨s.pc, s.pc + (if s.readReg64 .x10 = 0#64 then 20#64 else 4#64), s.sp, s.sp, []⟩] := by
  have step := seedCopyTest_effect s
  change ([⟨s.pc, (runDecoded seedCopyTest s).pc, s.sp, (runDecoded seedCopyTest s).sp, []⟩] :
    List InstructionObservation) = _
  rw [step.pc, step.stack]

private def copyByteEvents (pc sp src dst : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, src, 1⟩]⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, dst, 1⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩, ⟨pc + 12#64, pc - 4#64, sp, sp, []⟩]

private theorem copyByte_observed (s : Arm64.State)
    (r : s.mem.canRead (s.readReg64 .x20) 1 = true) (w : s.mem.canWrite (s.readReg64 .x11) 1 = true) :
    decodedEvents seedCopyByte s = copyByteEvents s.pc s.sp (s.readReg64 .x20) (s.readReg64 .x11) := by
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at r w
  have sub := addWithCarry64_sub (s.regs.regs 10#5) 1#64
  change (Arm64.AddWithCarry64 (s.regs.regs 10#5) 18446744073709551614#64 true).1 = _ at sub
  simp (config := {decide := true}) [decodedEvents, seedCopyByte, copyByteEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, BitVec.truncate_eq_setWidth, BitVec.add_assoc,
    BitVec.sub_eq_add_neg, r, w, sub]

def seedCopyCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => seedCopyCode n ++ (seedCopyTest ++ seedCopyByte)

theorem seedCopyCode_local (n : Nat) : (seedCopyCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have valid : (seedCopyTest ++ seedCopyByte).all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simpa only [seedCopyCode, List.all_append, ih, Bool.true_and] using valid

private theorem copyTest_keepsReg (s : Arm64.State) (reg : Arm64.Reg) :
    (runDecoded seedCopyTest s).readReg64 reg = s.readReg64 reg := by
  cases reg <;> simp [Arm64.State.readReg64, (seedCopyTest_effect s).regs, (seedCopyTest_effect s).stack]

set_option maxRecDepth 8192 in
theorem copyPrefix_tracePublic_at {base : Word} {s t : Arm64.State}
    {bytes : List (Array UInt8)} {off : Nat}
    (test : Crypto.Poly1305.ARM64.checkStraightLine (routineImage bytes) off seedCopyTest = true)
    (body : Crypto.Poly1305.ARM64.checkStraightLine (routineImage bytes) (off + 4) seedCopyByte = true)
    (total : Nat) (a : CopyGrants s total) (b : CopyGrants t total)
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (textS : (routineImage bytes base).CodeLoaded s.mem) (textT : (routineImage bytes base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x20 = t.readReg64 .x20) (dst : s.readReg64 .x11 = t.readReg64 .x11) :
    ∀ n ≤ total, ∃ events, Replay (routineImage bytes base) s (seedCopyCode n) events (copyPrefix s n) ∧
      Replay (routineImage bytes base) t (seedCopyCode n) events (copyPrefix t n) := by
  intro n fit
  induction n with
  | zero => exact ⟨[], .nil _ liveS, .nil _ liveT⟩
  | succ n ih =>
    let i : Fin total := ⟨n, by omega⟩
    let u := copyPrefix s n
    let v := copyPrefix t n
    let ua := runDecoded seedCopyTest u
    let va := runDecoded seedCopyTest v
    have p := copyPrefix_effect s total a n (by omega)
    have q := copyPrefix_effect t total b n (by omega)
    have frameU := seedCopyTest_effect u
    have frameV := seedCopyTest_effect v
    have endS := copyPrefix_effect s total a (n + 1) fit
    have endT := copyPrefix_effect t total b (n + 1) fit
    have uPC := p.pc.trans pcS
    have vPC := q.pc.trans pcT
    have eqStack := p.stack.trans (sp.trans q.stack.symm)
    have eqCount := p.left.trans q.left.symm
    have priorSrc := p.source.trans ((congrArg (· + BitVec.ofNat 64 n) src).trans q.source.symm)
    have priorDst := p.target.trans ((congrArg (· + BitVec.ofNat 64 n) dst).trans q.target.symm)
    obtain ⟨before, x, y⟩ := ih (by omega)
    have markedS := x.keeps_code (seedCopyCode_local n) textS
    have markedT := y.keeps_code (seedCopyCode_local n) textT
    obtain ⟨tests, testS⟩ := fragment_replay test uPC markedS (frameU.status.trans (p.status.trans liveS))
    obtain ⟨_, testT⟩ := fragment_replay test vPC markedT (frameV.status.trans (q.status.trans liveT))
    have agreeTest : decodedEvents seedCopyTest u = decodedEvents seedCopyTest v := by
      rw [copyTest_observed, copyTest_observed, uPC, vPC, eqStack, eqCount]
    have sameTest := testS.decoded_events.trans (agreeTest.trans testT.decoded_events.symm)
    have more : BitVec.ofNat 64 total - BitVec.ofNat 64 n ≠ 0#64 := by
      intro zero
      have eq : BitVec.ofNat 64 total = BitVec.ofNat 64 n := by
        rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 total) (BitVec.ofNat 64 n), zero, BitVec.zero_add]
      have numbers := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := a.fits; omega : total < 2^64),
        Nat.mod_eq_of_lt (by have := a.fits; omega : n < 2^64)] at numbers
      omega
    have siteS : ua.pc = base + BitVec.ofNat 64 (off + 4) := by
      rw [show ua.pc = _ from frameU.pc, show u.readReg64 .x10 = _ from p.left, if_neg more, uPC, BitVec.add_assoc, BitVec.ofNat_add]
    have siteT : va.pc = base + BitVec.ofNat 64 (off + 4) := by
      rw [show va.pc = _ from frameV.pc, show v.readReg64 .x10 = _ from q.left, if_neg more, vPC, BitVec.add_assoc, BitVec.ofNat_add]
    have testForms := checkStraightLine_permitted test
    obtain ⟨bytes, byteS⟩ := fragment_replay body siteS (testS.keeps_code testForms markedS)
      (endS.status.trans liveS)
    obtain ⟨_, byteT⟩ := fragment_replay body siteT (testT.keeps_code testForms markedT)
      (endT.status.trans liveT)
    have ru : ua.mem.canRead (ua.readReg64 .x20) 1 = true := by
      rw [show ua.mem = _ from frameU.memory, show ua.readReg64 .x20 = _ from copyTest_keepsReg u .x20,
        show u.readReg64 .x20 = _ from p.source]
      exact p.read _ _ (a.read i)
    have rv : va.mem.canRead (va.readReg64 .x20) 1 = true := by
      rw [show va.mem = _ from frameV.memory, show va.readReg64 .x20 = _ from copyTest_keepsReg v .x20,
        show v.readReg64 .x20 = _ from q.source]
      exact q.read _ _ (b.read i)
    have wu : ua.mem.canWrite (ua.readReg64 .x11) 1 = true := by
      rw [show ua.mem = _ from frameU.memory, show ua.readReg64 .x11 = _ from copyTest_keepsReg u .x11,
        show u.readReg64 .x11 = _ from p.target, p.write]
      exact a.write i
    have wv : va.mem.canWrite (va.readReg64 .x11) 1 = true := by
      rw [show va.mem = _ from frameV.memory, show va.readReg64 .x11 = _ from copyTest_keepsReg v .x11,
        show v.readReg64 .x11 = _ from q.target, q.write]
      exact b.write i
    have sameSP : ua.sp = va.sp := frameU.stack.trans (eqStack.trans frameV.stack.symm)
    have sameSrc : ua.readReg64 .x20 = va.readReg64 .x20 :=
      (copyTest_keepsReg u .x20).trans (priorSrc.trans (copyTest_keepsReg v .x20).symm)
    have sameDst : ua.readReg64 .x11 = va.readReg64 .x11 :=
      (copyTest_keepsReg u .x11).trans (priorDst.trans (copyTest_keepsReg v .x11).symm)
    have obs : decodedEvents seedCopyByte ua = decodedEvents seedCopyByte va := by
      rw [copyByte_observed _ ru wu, copyByte_observed _ rv wv, siteS, siteT, sameSP, sameSrc, sameDst]
    have sameByte := byteS.decoded_events.trans (obs.trans byteT.decoded_events.symm)
    exact ⟨before ++ (tests ++ bytes), x.append (testS.append byteS),
      y.append ((sameTest.symm ▸ testT).append (sameByte.symm ▸ byteT))⟩

set_option maxRecDepth 8192 in
theorem copy_tracePublic_at {base : Word} {s t : Arm64.State}
    {bytes : List (Array UInt8)} {off : Nat}
    (test : Crypto.Poly1305.ARM64.checkStraightLine (routineImage bytes) off seedCopyTest = true)
    (body : Crypto.Poly1305.ARM64.checkStraightLine (routineImage bytes) (off + 4) seedCopyByte = true)
    (total : Nat) (a : CopyGrants s total) (b : CopyGrants t total)
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (textS : (routineImage bytes base).CodeLoaded s.mem) (textT : (routineImage bytes base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x20 = t.readReg64 .x20) (dst : s.readReg64 .x11 = t.readReg64 .x11) :
    ∃ e, Replay (routineImage bytes base) s (seedCopyCode total ++ seedCopyTest) e (copyBuffer s total) ∧
      Replay (routineImage bytes base) t (seedCopyCode total ++ seedCopyTest) e (copyBuffer t total) := by
  obtain ⟨before, a', b'⟩ := copyPrefix_tracePublic_at test body total a b pcS pcT textS textT liveS liveT sp src dst total (by omega)
  have p := copyPrefix_effect s total a total (by omega)
  have q := copyPrefix_effect t total b total (by omega)
  have stepS := seedCopyTest_effect (copyPrefix s total)
  have stepT := seedCopyTest_effect (copyPrefix t total)
  obtain ⟨tail, x⟩ := fragment_replay test (p.pc.trans pcS)
    (a'.keeps_code (seedCopyCode_local total) textS) (stepS.status.trans (p.status.trans liveS))
  obtain ⟨_, y⟩ := fragment_replay test (q.pc.trans pcT)
    (b'.keeps_code (seedCopyCode_local total) textT) (stepT.status.trans (q.status.trans liveT))
  have equal : decodedEvents seedCopyTest (copyPrefix s total) = decodedEvents seedCopyTest (copyPrefix t total) := by
    rw [copyTest_observed, copyTest_observed, p.pc, q.pc, pcS, pcT, p.left, q.left, p.stack, q.stack, sp]
  have same := x.decoded_events.trans (equal.trans y.decoded_events.symm)
  exact ⟨before ++ tail, a'.append x, b'.append (same.symm ▸ y)⟩

set_option maxRecDepth 8192 in
theorem copyPrefix_tracePublic {base : Word} {s t : Arm64.State} (total : Nat) (a : CopyGrants s total) (b : CopyGrants t total)
    (pcS : s.pc = base + 172#64) (pcT : t.pc = base + 172#64)
    (textS : (SeedRoutine.update.image base).CodeLoaded s.mem) (textT : (SeedRoutine.update.image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x20 = t.readReg64 .x20) (dst : s.readReg64 .x11 = t.readReg64 .x11) :
    ∀ n ≤ total, ∃ events, Replay (SeedRoutine.update.image base) s (seedCopyCode n) events (copyPrefix s n) ∧
      Replay (SeedRoutine.update.image base) t (seedCopyCode n) events (copyPrefix t n) :=
  copyPrefix_tracePublic_at seedCopy_decodes.1 seedCopy_decodes.2 total a b pcS pcT textS textT liveS liveT sp src dst

set_option maxRecDepth 8192 in
theorem copy_tracePublic {base : Word} {s t : Arm64.State} (total : Nat) (a : CopyGrants s total) (b : CopyGrants t total)
    (pcS : s.pc = base + 172#64) (pcT : t.pc = base + 172#64)
    (textS : (SeedRoutine.update.image base).CodeLoaded s.mem) (textT : (SeedRoutine.update.image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x20 = t.readReg64 .x20) (dst : s.readReg64 .x11 = t.readReg64 .x11) :
    ∃ e, Replay (SeedRoutine.update.image base) s (seedCopyCode total ++ seedCopyTest) e (copyBuffer s total) ∧
      Replay (SeedRoutine.update.image base) t (seedCopyCode total ++ seedCopyTest) e (copyBuffer t total) :=
  copy_tracePublic_at seedCopy_decodes.1 seedCopy_decodes.2 total a b pcS pcT textS textT liveS liveT sp src dst

end Crypto.SHA512OneShot.ARM64
