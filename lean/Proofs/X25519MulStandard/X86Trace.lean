import Proofs.X25519MulStandard.X86PostPublic

namespace Crypto.X25519.Mul.Standard.X86_64


open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (Replay localAccesses operationChecked execute_append execute_live_before)
open Crypto.X86_64 (Event linear)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  left : s.regs.get .rsi = t.regs.get .rsi
  right : s.regs.get .rdi = t.regs.get .rdi
  dest : s.regs.get .rdx = t.regs.get .rdx

private theorem body_parts : body = entry ++ product ++ post ++ [restore, returnOK] := by
  simp only [body, post, List.append_assoc]

private theorem entry_pure (i : Instr) (hit : i ∈ entry) (s : Cpu) : localAccesses s i = some [] := by
  simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem serial_public {s t : Cpu} (same : SamePublic s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (leftS : SpanOutside (s.regs.get .rsi) (stackBase s))
    (rightS : SpanOutside (s.regs.get .rdi) (stackBase s))
    (leftT : SpanOutside (t.regs.get .rsi) (stackBase t))
    (rightT : SpanOutside (t.regs.get .rdi) (stackBase t)) :
    publicEvents program s = publicEvents program t := by
  have effectS := body_effect s liveS leftS rightS
  have effectT := body_effect t liveT leftT rightT
  let a := execute entry s
  let b := execute entry t
  let prodA := execute product a
  let prodB := execute product b
  let postA := execute post prodA
  let postB := execute post prodB
  have aStart := entry_effect s liveS
  have bStart := entry_effect t liveT
  have prePC : a.rip = b.rip := by
    rw [linear_address s entry (by decide +kernel) aStart.live,
      linear_address t entry (by decide +kernel) bStart.live, same.pc]
  have scratchSame : stackBase s = stackBase t := by unfold stackBase; rw [same.stack]
  have preAlign : ProductPointers a b :=
    ⟨bStart.left.trans (same.left.symm.trans aStart.left.symm),
     bStart.right.trans (same.right.symm.trans aStart.right.symm),
     bStart.stack.trans (scratchSame.symm.trans aStart.stack.symm),
     bStart.target.trans (same.dest.symm.trans aStart.target.symm)⟩
  have aSep : SeparateScratch a := by
    constructor
    · rw [aStart.left, aStart.stack]; exact leftS
    · rw [aStart.right, aStart.stack]; exact rightS
  have bSep : SeparateScratch b := by
    constructor
    · rw [bStart.left, bStart.stack]; exact leftT
    · rw [bStart.right, bStart.stack]; exact rightT
  obtain ⟨_, aSP, aTarget, aLive⟩ := product_effect a aStart.zero aStart.live aSep
  obtain ⟨_, bSP, bTarget, bLive⟩ := product_effect b bStart.zero bStart.live bSep
  have productPC : prodA.rip = prodB.rip := by
    rw [linear_address a product (by decide +kernel) aLive,
      linear_address b product (by decide +kernel) bLive, prePC]
  have postAlign : PostPointers prodA prodB :=
    ⟨bSP.trans (preAlign.stack.trans aSP.symm), bTarget.trans (preAlign.dest.trans aTarget.symm)⟩
  have restoreA : (execute [restore, returnOK] postA).ms = none := by
    have h := effectS.live
    rwa [body_parts, execute_append, execute_append, execute_append] at h
  have restoreB : (execute [restore, returnOK] postB).ms = none := by
    have h := effectT.live
    rwa [body_parts, execute_append, execute_append, execute_append] at h
  have aAfter := execute_live_before [restore, returnOK] postA restoreA
  have bAfter := execute_live_before [restore, returnOK] postB restoreB
  have postPC : postA.rip = postB.rip := by
    rw [linear_address prodA post (by decide +kernel) aAfter,
      linear_address prodB post (by decide +kernel) bAfter, productPC]
  have finalPC : (execute body s).rip = (execute body t).rip := by
    rw [linear_address s body (by decide +kernel) effectS.live,
      linear_address t body (by decide +kernel) effectT.live, same.pc]
  have finalSP : (execute body s).regs.get .rsp = (execute body t).regs.get .rsp :=
    effectS.stack.trans (same.stack.trans effectT.stack.symm)
  have returnObs : publicEvents [returnInstr] (execute body s) = publicEvents [returnInstr] (execute body t) := by
    simp [publicEvents, finalPC, finalSP, localAccesses, returnInstr,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]
  rw [program_body, publicEvents_append, returnObs]
  simp only [body_parts, publicEvents_append, execute_append]
  rw [pure_observe entry_pure (by decide +kernel) same.pc aStart.live bStart.live,
    product_observe preAlign prePC aLive bLive,
    post_observe postAlign productPC aAfter bAfter]
  have restored := pure_observe (ops := [restore, returnOK]) (fun i hit u => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> rfl) (by decide +kernel) postPC restoreA restoreB
  rw [restored]

theorem public_trace {base : Val} {a b : Authority} {s t x y : Cpu} {xs ys : List Event}
    (one : Replay instructions base a s program xs x)
    (two : Replay instructions base b t program ys y)
    (same : SamePublic s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (leftS : SpanOutside (s.regs.get .rsi) (stackBase s))
    (rightS : SpanOutside (s.regs.get .rdi) (stackBase s))
    (leftT : SpanOutside (t.regs.get .rsi) (stackBase t))
    (rightT : SpanOutside (t.regs.get .rdi) (stackBase t)) : xs = ys :=
  (replay_observes one).trans ((serial_public same liveS liveT leftS rightS leftT rightT).trans
    (replay_observes two).symm)

end Crypto.X25519.Mul.Standard.X86_64
