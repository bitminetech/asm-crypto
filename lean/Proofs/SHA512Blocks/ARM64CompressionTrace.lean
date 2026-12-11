import Proofs.SHA512Blocks.ARM64Compression

namespace Crypto.SHA512Blocks.ARM64

open Crypto.AES128CTR.ARM64 (nativeSaved decoded_register_frame)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Reference.SHA512Block (Block Word)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512OneShot.ARM64 (BlockPublic LoopInputs blockTraceLength runBlocks_tracePublic runBlocks_keepsRegisters)

structure PubliclyAgrees (s t : Arm64.State) : Prop where
  body : BlockPublic s t
  countAddress : s.readReg64 .x2 = t.readReg64 .x2
  returnPC : s.readReg64 .lr = t.readReg64 .lr

set_option maxRecDepth 8192 in
theorem returned_tracePublic {base : Word} {s t : Arm64.State} (left right : List Block)
    (lengths : left.length = right.length) (fit : left.length < 2 ^ 64)
    (a : LoopInputs left (prepared s)) (b : LoopInputs right (prepared t))
    (pcS : s.pc = base) (pcT : t.pc = base)
    (loadS : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (loadT : t.mem.canRead (t.readReg64 .x2) 8 = true)
    (textS : (blockProgram base).CodeLoaded s.mem) (textT : (blockProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (same : PubliclyAgrees s t)
    (countS : countValue s = BitVec.ofNat 64 left.length)
    (countT : countValue t = BitVec.ofNat 64 right.length) :
    ∃ code events,
      Replay (blockProgram base) s code events (returned s left.length) ∧
      Replay (blockProgram base) t code events (returned t right.length) ∧
      code.all localInstruction = true ∧ events.length ≤ 16000 * left.length + 6 ∧
      events.length = blockTraceLength * left.length + 6 := by
  have frontS := prepared_view s loadS
  have frontT := prepared_view t loadT
  obtain ⟨_, beginS⟩ := fragment_replay nativeGate_bound (by simpa using pcS) textS
    (frontS.status.trans liveS)
  obtain ⟨_, beginT⟩ := fragment_replay nativeGate_bound (by simpa using pcT) textT
    (frontT.status.trans liveT)
  have countSame : countValue s = countValue t := countS.trans (by rw [lengths]; exact countT.symm)
  have beginMatch : decodedEvents nativeGate s = decodedEvents nativeGate t :=
    nativeGate_public loadS loadT same.body.pc same.body.stack same.countAddress countSame
  have setup : BlockPublic (prepared s) (prepared t) := ⟨by
      rw [frontS.cursor, frontT.cursor, same.body.pc, countSame],
    frontS.stack.trans ((congrArg (· - 640#64) same.body.stack).trans frontT.stack.symm),
    frontS.source.trans (same.body.source.trans frontT.source.symm),
    frontS.hash.trans (same.body.hash.trans frontT.hash.symm)⟩
  have active (h : left ≠ []) : countValue s ≠ 0#64 := by
    intro zero
    have n := congrArg BitVec.toNat (countS.symm.trans zero)
    change left.length % 2 ^ 64 = 0 at n
    rw [Nat.mod_eq_of_lt fit] at n
    exact h (List.length_eq_zero_iff.mp n)
  have pS (h : left ≠ []) : (prepared s).pc = base + 12#64 := by
    rw [frontS.cursor, pcS, if_neg (active h)]
  have pT (h : right ≠ []) : (prepared t).pc = base + 12#64 := by
    rw [← setup.pc]
    apply pS
    intro impossible
    apply h
    apply List.length_eq_zero_iff.mp
    simpa [impossible] using lengths.symm
  obtain ⟨_, _, middleS, middleT, after, returnSite, finalTextS, finalTextT, forms, bound, exactBound⟩ :=
    runBlocks_tracePublic left right lengths fit a b pS pT
      (beginS.keeps_code (checkStraightLine_permitted nativeGate_bound) textS)
      (beginT.keeps_code (checkStraightLine_permitted nativeGate_bound) textT)
      beginS.done_running beginT.done_running setup (frontS.count.trans countS) (frontT.count.trans countT)
  have exitS : (computed s left.length).pc = base + 920#64 := by
    by_cases empty : left = []
    · subst left
      change (prepared s).pc = _
      have zero : countValue s = 0#64 := countS
      rw [frontS.cursor, pcS, if_pos zero]
    · exact returnSite empty
  have exitT : (computed t right.length).pc = base + 920#64 := after.pc.symm.trans exitS
  have kept (u : Arm64.State) (n : Nat) : (computed u n).readReg64 .lr = u.readReg64 .lr :=
    ((decoded_register_frame nativeSaved nativeGate u (by decide +kernel)).trans
      (runBlocks_keepsRegisters (prepared u) n)).regs 30 (by decide)
  have returnMatch : decodedEvents nativeReturn (computed s left.length) =
      decodedEvents nativeReturn (computed t right.length) :=
    nativeReturn_public (exitS.trans exitT.symm) after.stack
      ((kept s _).trans (same.returnPC.trans (kept t _).symm))
  have live (u : Arm64.State) :
      (Crypto.ARM64.Imported.runDecoded nativeReturn u).status = u.status := by
    rw [nativeReturn_effect]
    rfl
  obtain ⟨_, endS⟩ := fragment_replay nativeReturn_bound (by simpa using exitS) finalTextS
    ((live _).trans middleS.done_running)
  obtain ⟨_, endT⟩ := fragment_replay nativeReturn_bound (by simpa using exitT) finalTextT
    ((live _).trans middleT.done_running)
  rw [beginS.decoded_events] at beginS
  rw [beginT.decoded_events, ← beginMatch] at beginT
  rw [endS.decoded_events] at endS
  rw [endT.decoded_events] at endT
  unfold computed at returnMatch
  rw [← returnMatch] at endT
  refine ⟨_, _, (beginS.append middleS).append endS, (beginT.append middleT).append endT, ?_, ?_, ?_⟩
  · have start : nativeGate.all localInstruction = true := by decide +kernel
    have finish : nativeReturn.all localInstruction = true := by decide +kernel
    simp [List.all_append, start, finish, forms]
  · rw [List.length_append, List.length_append, beginS.event_count, endS.event_count]
    have short : nativeGate.length + nativeReturn.length = 6 := by decide +kernel
    omega
  · rw [List.length_append, List.length_append, beginS.event_count, endS.event_count, exactBound]
    have short : nativeGate.length + nativeReturn.length = 6 := by decide +kernel
    omega

end Crypto.SHA512Blocks.ARM64
