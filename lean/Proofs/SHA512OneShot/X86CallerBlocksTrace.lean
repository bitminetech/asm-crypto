import Proofs.SHA512OneShot.X86CompressorPlacement

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText fragment_keepsText)
open Crypto.Poly1305.X86_64 (move_effect move)

private theorem updateFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode updateImage (base + 176#64) v = routineFetch base .update v :=
  fun _ => rfl

private def noBlocksEvents (pc : Val) : List Event :=
  [(pc, updateNoBlocksCode[0]!, []), (pc + 3#64, updateNoBlocksCode[1]!, []),
    (pc + 7#64, updateNoBlocksCode[2]!, [])]

private theorem noBlocks_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateNoBlocksCode s = noBlocksEvents s.rip := by
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    blockObservation, updateNoBlocksCode, noBlocksEvents, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, BitVec.add_assoc]


private def callArgsEvents (pc : Val) : List Event :=
  [(pc, updateFullArguments[0]!, []), (pc + 3#64, updateFullArguments[1]!, []),
    (pc + 6#64, updateFullArguments[2]!, []), (pc + 9#64, updateFullArguments[3]!, []),
    (pc + 13#64, updateFullArguments[4]!, [])]

private theorem callArgs_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateFullArguments s = callArgsEvents s.rip := by
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    blockObservation, updateFullArguments, callArgsEvents, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, BitVec.add_assoc]

private theorem updateGate_access {base s m extent auth} (call : CallerEntry base s m extent auth)
    (loaded : loaded updateImage (base + 176#64) (callerBlockFront s)) :
    UpdateAccess (base + 176#64) (logicalAuthority base s m extent) (callerBlockFront s) updateNoBlocksCode := by
  have inputs := callerUpdateBlocks call
  have front := callerUpdateFront call
  have gates := updateBlockGate_effect _ inputs.live inputs.skip
  have site : (callerBlockFront s).rip = base + 176#64 + BitVec.ofNat 64 126 := by
    rw [BitVec.add_assoc]
    exact front.pc
  exact fragmentPlacement_fromText (off := 126) (by decide +kernel) site loaded
    (codeAuthority call updateImage 176 (by decide +kernel))
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ gates.live

set_option maxRecDepth 8192 in
private theorem updateCompressor_call {base s m extent auth}
    (call : CallerEntry base s m extent auth) (present : messageBlocks m.bytes.data ≠ [])
    (loaded : loaded updateImage (base + 176#64) (updateGate (callerBlockFront s))) :
    let g := updateGate (callerBlockFront s)
    let u := run updateFullArguments g
    UpdateAccess (base + 176#64) (logicalAuthority base s m extent) g updateFullArguments ∧
    SeedCallPlacement updateImage (base + 176#64) (logicalAuthority base s m extent) u 151 340#64 := by
  let g := updateGate (callerBlockFront s)
  let u := run updateFullArguments g
  let blocks := messageBlocks m.bytes.data
  have input := callerUpdateBlocks call
  have front := callerUpdateFront call
  have gates := updateBlockGate_effect _ input.live input.skip
  have nonzero : (callerBlockFront s).regs.get .r12 >>> 7 ≠ 0#64 := by
    intro zero
    have z := congrArg BitVec.toNat (input.count.symm.trans zero)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt input.fits] at z
    exact present (List.length_eq_zero_iff.mp z)
  have pos : g.rip = base + 176#64 + BitVec.ofNat 64 135 := by
    rw [show g.rip = _ from gates.pc, if_neg nonzero, show (callerBlockFront s).rip = _ from front.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have rules := codeAuthority call updateImage 176 (by decide +kernel)
  have args := fullArguments_effect g gates.live
  have ready : UpdateAccess (base + 176#64) (logicalAuthority base s m extent) g updateFullArguments :=
    fragmentPlacement_fromText (off := 135) (by decide +kernel) pos loaded rules
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ args.live
  have pc : u.rip = base + 176#64 + BitVec.ofNat 64 151 := by
    rw [show u.rip = _ from args.pc, pos, BitVec.add_assoc]
    rfl
  have sp : u.regs.get .rsp = s.regs.get .rsp - 328#64 := args.stack.trans (gates.stack.trans front.stack)
  refine ⟨ready, ⟨pc, fragment_keepsText ready rules loaded, args.live, ⟨?_, ?_⟩, ?_⟩⟩
  · rintro p ⟨j, fit, rfl⟩
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have width : 156 ≤ Crypto.Keccak256.byteLength updateImage := by decide +kernel
    exact rules.code _ (by change j < 5 at fit; omega)
  · intro a used p byte
    rw [seedCallAccess, List.mem_singleton] at used
    subst a
    obtain ⟨j, fit, rfl⟩ := byte
    change canonical (u.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ _
    rw [sp, BitVec.sub_sub]
    exact frameByte_write call 336 j (by decide) (by change j < 8 at fit; omega)
  · rw [pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    simpa only [BitVec.add_zero] using (blockImage_read call 0 0 (by decide)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem callerBlocks_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (inPtr : s.regs.get .rdi = t.regs.get .rdi)
    (offset : m.offset = n.offset) (size : m.bytes.size = n.bytes.size)
    (textS : loaded updateImage (base + 176#64) (callerBlockFront s))
    (textT : loaded updateImage (base + 176#64) (callerBlockFront t))
    (blockS : loaded blockImage (base + 672#64) (callerBlockFront s))
    (blockT : loaded blockImage (base + 672#64) (callerBlockFront t)) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) (callerBlockFront s) es
      (afterFullBlocks (callerBlockFront s) (messageBlocks m.bytes.data)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (callerBlockFront t) es
      (afterFullBlocks (callerBlockFront t) (messageBlocks n.bytes.data)) ∧
      es.length ≤ 10008 * (messageBlocks m.bytes.data).length + 64 := by
  let s' := callerBlockFront s
  let t' := callerBlockFront t
  let l := messageBlocks m.bytes.data
  let r := messageBlocks n.bytes.data
  have va := callerUpdateFront left
  have vb := callerUpdateFront right
  have pc := va.pc.trans vb.pc.symm
  have inputS := callerUpdateBlocks left
  have inputT := callerUpdateBlocks right
  obtain ⟨_, gateS, gateT⟩ := seedReplay_matched (updateGate_access left textS) (updateGate_access right textT)
    (by rw [noBlocks_observed _ inputS.live, noBlocks_observed _ inputT.live, show s'.rip = t'.rip from pc])
  have frontS := LinkedReplay.fromScalar (updateFetch base) gateS
  have frontT := LinkedReplay.fromScalar (updateFetch base) gateT
  have lengths : l.length = r.length := by
    unfold l r
    rw [messageBlocks_length, messageBlocks_length]
    exact congrArg (fun n : Nat => n / 128) size
  change ∃ es, LinkedReplay base _ s' es (afterFullBlocks s' l) ∧
    LinkedReplay base _ t' es (afterFullBlocks t' r) ∧ es.length ≤ 10008 * l.length + 64
  by_cases absent : l = []
  · have absentT : r = [] := List.length_eq_zero_iff.mp (by rw [← lengths, absent]; rfl)
    rw [afterFullBlocks, afterFullBlocks, absent, absentT]
    exact ⟨_, frontS, frontT, by rw [gateS.event_count]; decide +kernel⟩
  · have presentT : r ≠ [] := fun zero => absent (List.length_eq_zero_iff.mp (by rw [lengths, zero]; rfl))
    have codeS := codeAuthority left updateImage 176 (by decide +kernel)
    have codeT := codeAuthority right updateImage 176 (by decide +kernel)
    have a := updateCompressor_call left absent (frontS.keepsText textS codeS)
    have b := updateCompressor_call right presentT (frontT.keepsText textT codeT)
    have ga := updateBlockGate_effect s' inputS.live inputS.skip
    have gb := updateBlockGate_effect t' inputT.live inputT.skip
    have blockCount : s'.regs.get .r12 >>> 7 = t'.regs.get .r12 >>> 7 :=
      inputS.count.trans ((congrArg (BitVec.ofNat 64) lengths).trans inputT.count.symm)
    have argsPC : (updateGate s').rip = (updateGate t').rip := by
      rw [show (updateGate s').rip = _ from ga.pc, show (updateGate t').rip = _ from gb.pc,
        show s'.rip = t'.rip from pc, blockCount]
    obtain ⟨_, argsS, argsT⟩ := seedReplay_matched a.1 b.1
      (by
        change blockObservation updateFullArguments (run updateNoBlocksCode s') =
          blockObservation updateFullArguments (run updateNoBlocksCode t')
        rw [callArgs_observed _ ga.live, callArgs_observed _ gb.live, show (run updateNoBlocksCode s').rip =
          (run updateNoBlocksCode t').rip from argsPC])
    have av := fullArguments_effect (updateGate s') ga.live
    have bv := fullArguments_effect (updateGate t') gb.live
    have sameSP := av.stack.trans (ga.stack.trans (va.stack.trans
      ((congrArg (fun p : Val => p - 328#64) sp).trans (vb.stack.symm.trans (gb.stack.symm.trans bv.stack.symm)))))
    have decode : Crypto.X86_64.FieldReplay.decodeAt seedDecode updateImage 151 = some (seedCall 340#64) := by decide +kernel
    obtain ⟨_, jumpS, jumpT, jumpCount⟩ := call_matched (updateFetch base) a.2 b.2 (by decide) decode sameSP
    have prepS := (frontS.append (LinkedReplay.fromScalar (updateFetch base) argsS)).append jumpS
    have prepT := (frontT.append (LinkedReplay.fromScalar (updateFetch base) argsT)).append jumpT
    have sa := callerCompressorSite left absent
    have sb := callerCompressorSite right presentT
    have readyS := callerCompressorInput left absent
    have readyT := callerCompressorInput right presentT
    let x := enterFullCall s'
    let y := enterFullCall t'
    have pointers : CompressionPublicMatch x y := by
      refine ⟨⟨sa.pc.trans sb.pc.symm, sa.stack.trans ((congrArg (fun p : Val => p - 336#64) sp).trans sb.stack.symm), ?_⟩, ?_⟩
      · rw [show x.regs.get .rsi = _ from sa.source, show y.regs.get .rsi = _ from sb.source, inPtr, offset]
      · exact sa.hash.trans ((congrArg (fun p : Val => p - 264#64) sp).trans sb.hash.symm)
    have startTextS := prepS.keepsText blockS (codeAuthority left blockImage 672 (by decide +kernel))
    have startTextT := prepT.keepsText blockT (codeAuthority right blockImage 672 (by decide +kernel))
    obtain ⟨_, _, ps, pt, bound⟩ := runCompressor_tracePublic l r lengths
      (streamCompressorPlacement left absent startTextS) (streamCompressorPlacement right presentT startTextT)
      readyS.ready readyT.ready pointers readyS.live readyT.live readyS.value readyT.value readyS.skip readyT.skip
    have decodeBlock : ∀ v, Crypto.X86_64.FieldReplay.fetch decodeChunk blockImage (base + 672#64) v =
        routineFetch base .blocks v := fun _ => rfl
    rw [afterFullBlocks, afterFullBlocks, if_neg (by simpa [List.isEmpty_iff] using absent),
      if_neg (by simpa [List.isEmpty_iff] using presentT)]
    exact ⟨_, prepS.append (LinkedReplay.fromScalar decodeBlock ps), prepT.append (LinkedReplay.fromScalar decodeBlock pt), by
      simp only [List.length_append, gateS.event_count, argsS.event_count, jumpCount]
      have : updateNoBlocksCode.length + updateFullArguments.length = 8 := rfl
      omega⟩

end Crypto.SHA512OneShot.X86_64
