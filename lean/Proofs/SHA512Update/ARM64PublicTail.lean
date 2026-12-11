import Proofs.SHA512Update.ARM64PublicFront
import Proofs.SHA512Blocks.ARM64OrdinaryWrapperCallsTrace

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (restoreCode restore_code_events frameReturnEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (update_frame linkLocal publicArgs_trace updateTailArguments
  updateTail_tracePublic UpdateTailGrants updateCopied updateReturned)
open Crypto.SHA512Block.ARM64 (updateTailArgsCode seedStatusZero seedCopyTest seedCopyTest_effect)
open Crypto.SHA512OneShot.ARM64 (copyBuffer_data copyPrefix_effect copyPrefix seedCopyCode)

set_option maxRecDepth 8192 in
theorem return_matched {base a b s t}
    (one : ReturnPlacement a s) (two : ReturnPlacement b t)
    (pcS : s.pc = base + 208#64) (pcT : t.pc = base + 208#64)
    (codeS : (program base).CodeLoaded s.mem) (codeT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (liveA : a.status = .Running) (liveB : b.status = .Running)
    (stack : a.sp = b.sp) (link : a.readReg64 .lr = b.readReg64 .lr) :
    ∃ events, LinkedReplay s events (finish s) ∧ LinkedReplay t events (finish t) ∧ events.length ≤ 32 := by
  let zero := runDecoded seedStatusZero
  have oldSP := one.stack.trans ((congrArg (· - 112#64) stack).trans two.stack.symm)
  obtain ⟨_, ss, ts, bottom, cost⟩ := publicArgs_trace status_checked (by decide +kernel) (by decide +kernel)
    pcS pcT codeS codeT (show (zero s).status = .Running from liveS)
    (show (zero t).status = .Running from liveT) oldSP
  have next (u : Arm64.State) (h : u.pc = base + 208#64) : (zero u).pc = base + 212#64 := by
    change u.pc + 4#64 = _
    rw [h, BitVec.add_assoc]
    rfl
  have pc (u : Arm64.State) (h : u.pc = base + 208#64) :
      (zero u).pc = base + BitVec.ofNat 64 212 := next u h
  have after {entry u : Arm64.State} (g : ReturnPlacement entry u) (h : u.status = .Running) (running : entry.status = .Running) :
      (finish u).status = .Running := by
    have dst : (zero u).sp = entry.sp - 112#64 := g.stack
    have live : (zero u).status = .Running := h
    have loaded : ∀ i : Fin 12, (zero u).mem.canRead (entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      change ∀ i : Fin 12, u.mem.canRead (entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [← g.stack]
      exact g.read
    have words : ∀ i : Fin 12, (zero u).mem.read64 (entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
        entry.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) := by
      change ∀ i : Fin 12, u.mem.read64 (entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
        entry.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
      rw [← g.stack]
      exact g.saved
    exact (Crypto.SHA512Block.ARM64.restoreFromWords entry (zero u) _ g.bottom dst loaded words
      (live.trans running.symm)).status.trans running
  obtain ⟨_, sr⟩ := fragment_replay update_frame.2 (pc s pcS) (ss.keepsCode codeS) (after one liveS liveA)
  obtain ⟨_, tr⟩ := fragment_replay update_frame.2 (pc t pcT) (ts.keepsCode codeT) (after two liveT liveB)
  have observed {entry u : Arm64.State} (g : ReturnPlacement entry u) :
      Crypto.HMACSHA256.ARM64.decodedEvents (restoreCode 112#64) (zero u) =
        frameReturnEvents (zero u).pc (zero u).sp 112#64 (entry.readReg64 .lr) := by
    have aligned : (zero u).spAligned = true := beq_iff_eq.mpr
      ((congrArg (fun p : Word => p &&& 15#64 = 0#64) g.stack).mpr g.bottom)
    exact (restore_code_events (zero u) _ aligned g.read).trans
      (congrArg (frameReturnEvents (zero u).pc (zero u).sp 112#64) (g.saved ⟨1, by decide⟩))
  have same := sr.decoded_events.trans ((observed one).trans
    ((congrArg₂ (fun p sp => frameReturnEvents p sp 112#64 (a.readReg64 .lr))
      ((next s pcS).trans (next t pcT).symm) bottom).trans
      ((congrArg (frameReturnEvents (zero t).pc (zero t).sp 112#64) link).trans
      ((observed two).symm.trans tr.decoded_events.symm))))
  have forms := linkLocal (checkStraightLine_permitted update_frame.2)
  refine ⟨_, ss.append (LinkedReplay.from sr forms), ts.append (same.symm ▸ LinkedReplay.from tr forms), ?_⟩
  simp only [List.length_append, cost, sr.event_count]
  decide +kernel

private theorem tail_args_checked : checkStraightLine program 180 updateTailArgsCode = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem seedCopyCost (n : Nat) : (seedCopyCode n).length = n * 5 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [seedCopyCode, List.length_append, ih]
    have : (seedCopyTest ++ Crypto.SHA512Block.ARM64.seedCopyByte).length = 5 := rfl
    omega

theorem tail_matched {base a b s t n}
    (one : UpdateTailGrants a s n) (two : UpdateTailGrants b t n)
    (pcS : s.pc = base + 180#64) (pcT : t.pc = base + 180#64)
    (codeS : (program base).CodeLoaded s.mem) (codeT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (liveA : a.status = .Running) (liveB : b.status = .Running)
    (stack : a.sp = b.sp) (link : a.readReg64 .lr = b.readReg64 .lr)
    (sp : s.sp = t.sp) (src : s.readReg64 .x20 = t.readReg64 .x20)
    (ctx : s.readReg64 .x19 = t.readReg64 .x19) :
    ∃ events, LinkedReplay s events (updateReturned s n) ∧ LinkedReplay t events (updateReturned t n) ∧ events.length ≤ 5 * n + 40 := by
  let args := runDecoded updateTailArgsCode
  obtain ⟨_, viewS, startS, activeS⟩ := updateTailArguments s pcS codeS liveS
  obtain ⟨_, viewT, startT, activeT⟩ := updateTailArguments t pcT codeT liveT
  obtain ⟨_, argsS, argsT, equalSP, argCost⟩ := publicArgs_trace tail_args_checked (by decide +kernel) (by decide +kernel)
    pcS pcT codeS codeT activeS activeT sp
  obtain ⟨_, cs, ct⟩ := updateTail_tracePublic n one.copy two.copy startS startT
    (argsS.keepsCode codeS) (argsT.keepsCode codeT) activeS activeT equalSP
    (viewS.source.trans (src.trans viewT.source.symm))
    (viewS.target.trans ((congrArg (· + 72#64) ctx).trans viewT.target.symm))
  have forms : (seedCopyCode n ++ seedCopyTest).all localInstruction = true := by
    simp only [List.all_append, Crypto.SHA512OneShot.ARM64.seedCopyCode_local, Bool.true_and]
    decide +kernel
  have left := argsS.append (LinkedReplay.from cs (linkLocal forms))
  have right := argsT.append (LinkedReplay.from ct (linkLocal forms))
  have copied (u : Arm64.State) {entry : Arm64.State} (g : UpdateTailGrants entry u n)
      (pos : (args u).pc = base + 188#64) (active : (args u).status = .Running) :
      (updateCopied u n).pc = base + 208#64 ∧ (updateCopied u n).status = .Running ∧
        ReturnPlacement entry (updateCopied u n) := by
    refine ⟨?_, ?_, g.bottom, g.stack, ?_, ?_⟩
    · rw [show (updateCopied u n).pc = _ from (copyBuffer_data (args u) n g.copy).1, pos, BitVec.add_assoc]
      rfl
    · exact (seedCopyTest_effect (copyPrefix (args u) n)).status.trans
        ((copyPrefix_effect (args u) n g.copy n (Nat.le_refl n)).status.trans active)
    · intro i
      rw [show (updateCopied u n).sp = entry.sp - 112#64 from g.stack]
      exact g.read i
    · intro i
      rw [show (updateCopied u n).sp = entry.sp - 112#64 from g.stack]
      exact g.words i
  obtain ⟨pcA, copiedA, gs⟩ := copied s one startS activeS
  obtain ⟨pcB, copiedB, gt⟩ := copied t two startT activeT
  obtain ⟨_, es, et, returnCost⟩ := return_matched gs gt pcA pcB (left.keepsCode codeS) (right.keepsCode codeT)
    copiedA copiedB liveA liveB stack link
  refine ⟨_, left.append es, right.append et, ?_⟩
  simp only [List.length_append, argCost, cs.event_count, seedCopyCost]
  have : updateTailArgsCode.length + seedCopyTest.length ≤ 8 := by decide +kernel
  omega

end Crypto.SHA512Update.ARM64
