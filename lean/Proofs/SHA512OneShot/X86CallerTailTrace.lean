import Proofs.SHA512OneShot.X86CallerBlocksTrace
import Proofs.SHA512OneShot.X86TailCopyAdmission
import Proofs.SHA512OneShot.X86CallerUpdateReturn
import Proofs.Ed25519PublicKey.X86SHAUpdateReturnAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length tailCount)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText SHAUpdateReturnMemory seedUpdate_returnFromMemory)

private theorem updateFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode updateImage (base + 176#64) v = routineFetch base .update v :=
  fun _ => rfl

private def copyArgsEvents (pc : Val) : List Event :=
  [(pc, updateCopyArgsCode[0]!, []), (pc + 3#64, updateCopyArgsCode[1]!, []),
    (pc + 7#64, updateCopyArgsCode[2]!, [])]

private theorem copyArgs_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateCopyArgsCode s = copyArgsEvents s.rip := by
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    blockObservation, updateCopyArgsCode, copyArgsEvents, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, BitVec.add_assoc]


private theorem tailLength {base s m extent auth} (call : CallerEntry base s m extent auth) :
    ((callerBlockFront s).regs.get .r12).toNat % 128 = m.bytes.size % 128 := by
  rw [show (callerBlockFront s).regs.get .r12 = _ from (callerUpdateFront call).length,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.memory.countFits]

set_option maxRecDepth 8192 in
private theorem tailMemory {base s m extent auth} (call : CallerEntry base s m extent auth)
    (text : loaded updateImage (base + 176#64) (updateTailEntry (callerBlockFront s) (messageBlocks m.bytes.data))) :
    TailCopyMemory (base + 176#64) (logicalAuthority base s m extent)
      (updateTailEntry (callerBlockFront s) (messageBlocks m.bytes.data)) (m.bytes.size % 128) := by
  let f := callerBlockFront s
  let blocks := messageBlocks m.bytes.data
  let a := afterFullBlocks f blocks
  let u := updateTailEntry f blocks
  let n := m.bytes.size % 128
  have ready := callerUpdateData call
  have front := callerUpdateFront call
  have full := updateBlocks_result f blocks ready.compressed
  have args := updateCopyArgs_effect a full.live
  have source : u.regs.get .rbp = f.regs.get .rbp + (BitVec.ofNat 64 blocks.length <<< 7) := args.source.trans full.source
  have target : u.regs.get .rdi = f.regs.get .rbx + 72#64 := args.dest.trans (congrArg (fun p : Val => p + 72#64) full.context)
  have pc : u.rip = f.rip + 41#64 := by
    rw [show u.rip = _ from args.pc, full.pc, BitVec.add_assoc]
    rfl
  have zero : u.regs.get .rcx = BitVec.ofNat 64 n := by
    rw [show u.regs.get .rcx = _ from args.count, show a.regs.get .r12 = _ from full.length]
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, tailLength call, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt ((Nat.mod_lt m.bytes.size (by decide : 0 < 128)).trans (by decide))).symm
  have pos : u.rip = base + 176#64 + 167#64 := by
    rw [pc, show f.rip = _ from front.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  refine ⟨text, codeAuthority call updateImage 176 (by decide +kernel), pos,
    ⟨Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)), args.live, zero, by rw [pc]; exact ready.copyPC,
      by rw [pc, BitVec.add_assoc]; exact ready.exitPC, ?_⟩, ?_, ?_⟩
  · intro j
    rw [source, target]
    let k : Fin ((f.regs.get .r12).toNat % 128) := ⟨j.val, (tailLength call).symm ▸ j.isLt⟩
    have bound := (ready.tail k).2.2
    change (f.regs.get .r12).toNat % 128 ≤
      (f.regs.get .rbp + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 j.val -
        (f.regs.get .rbx + 72#64)).toNat at bound
    rw [show (f.regs.get .r12).toNat % 128 = _ from tailLength call] at bound
    exact bound
  · intro j fit
    rw [source, show f.regs.get .rbp = _ from front.source, fullBlockBytes m call.memory.countFits,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := s.regs.get .rdi + BitVec.ofNat 64 m.offset + BitVec.ofNat 64 (128 * blocks.length + j)
    have hit : ((callMemory base s extent).payload m).Contains p :=
      caller_region_contains_offset _ call.memory.payload_valid _ (tailInPayload m j fit)
    exact ⟨call.canonical p (.inl (.inl (.inl (call.memory.payload_inside hit)))), .inl (.inr (.inl hit))⟩
  · intro j fit
    rw [target, show f.regs.get .rbx = _ from front.context]
    have atBuffer : s.regs.get .rsp - 264#64 + 72#64 = s.regs.get .rsp - 192#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [atBuffer]
    exact frameByte_write call 192 j (by decide) (by have := Nat.mod_lt m.bytes.size (by decide : 0 < 128); omega)

set_option maxRecDepth 8192 in
private theorem updateReturnMemory {base s m extent auth} (call : CallerEntry base s m extent auth)
    (text : loaded updateImage (base + 176#64) (callerUpdateBody s m)) :
    SHAUpdateReturnMemory (base + 176#64) (logicalAuthority base s m extent) (callerUpdateBody s m) := by
  have f := callerUpdateFront call
  have r := updateBody_result (callerBlockFront s) (messageBlocks m.bytes.data) (callerUpdateData call)
  have a := updateBody_control (callerBlockFront s) (messageBlocks m.bytes.data) (callerUpdateData call)
  have pos : (callerUpdateBody s m).rip = base + 176#64 + 189#64 := by
    rw [show (callerUpdateBody s m).rip = _ from r.cursor, show (callerBlockFront s).rip = _ from f.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : canonical ((callerUpdateBody s m).mem.readSize .q ((callerUpdateBody s m).regs.get .rsp + 56#64)) = true := by
    rw [← show 8#64 + 48#64 = 56#64 from rfl, ← BitVec.add_assoc, callerUpdateBody_link call]
    simpa [BitVec.add_zero] using ((codeAuthority call wrapperImage 0 (by decide +kernel)).code 42 (by decide +kernel)).1
  refine ⟨a.live, pos, text, codeAuthority call updateImage 176 (by decide +kernel), link, ?_⟩
  intro j fit
  have atStack : (callerUpdateBody s m).regs.get .rsp + 8#64 = s.regs.get .rsp - 320#64 := by
    rw [show (callerUpdateBody s m).regs.get .rsp = _ from a.stack, show (callerBlockFront s).regs.get .rsp = _ from f.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [atStack]
  exact frameByte_read call 320 j (by decide) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem callerUpdate_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (inPtr : s.regs.get .rdi = t.regs.get .rdi)
    (offset : m.offset = n.offset) (size : m.bytes.size = n.bytes.size) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) s es (callerUpdated s m) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t es (callerUpdated t n) ∧
      es.length ≤ 10008 * (messageBlocks m.bytes.data).length + 2400 := by
  let l := messageBlocks m.bytes.data
  let r := messageBlocks n.bytes.data
  let p := callerBlockFront s
  let q := callerBlockFront t
  let x := afterFullBlocks p l
  let y := afterFullBlocks q r
  have codeS := codeAuthority left updateImage 176 (by decide +kernel)
  have codeT := codeAuthority right updateImage 176 (by decide +kernel)
  obtain ⟨_, frontS, frontT, frontBound⟩ := callerUpdateFront_trace left right sp inPtr
  have mapS := frontS.keepsText left.image.stream codeS
  have mapT := frontT.keepsText right.image.stream codeT
  obtain ⟨_, blocksS, blocksT, blocksBound⟩ := callerBlocks_trace left right sp inPtr offset size mapS mapT
    (frontS.keepsText left.image.compress (codeAuthority left blockImage 672 (by decide +kernel)))
    (frontT.keepsText right.image.compress (codeAuthority right blockImage 672 (by decide +kernel)))
  have ax := updateBlocks_result p l (callerUpdateBlocks left)
  have by_ := updateBlocks_result q r (callerUpdateBlocks right)
  have fx := callerUpdateFront left
  have fy := callerUpdateFront right
  have posX : x.rip = base + 176#64 + BitVec.ofNat 64 156 := by
    rw [show x.rip = _ from ax.pc, show p.rip = _ from fx.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have posY : y.rip = base + 176#64 + BitVec.ofNat 64 156 := by
    rw [show y.rip = _ from by_.pc, show q.rip = _ from fy.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have ux := updateCopyArgs_effect x ax.live
  have vy := updateCopyArgs_effect y by_.live
  have prepS : UpdateAccess (base + 176#64) (logicalAuthority base s m extentS) x updateCopyArgsCode :=
    fragmentPlacement_fromText (off := 156) (by decide +kernel) posX (blocksS.keepsText mapS codeS) codeS
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ ux.live
  have prepT : UpdateAccess (base + 176#64) (logicalAuthority base t n extentT) y updateCopyArgsCode :=
    fragmentPlacement_fromText (off := 156) (by decide +kernel) posY (blocksT.keepsText mapT codeT) codeT
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ vy.live
  obtain ⟨_, argsS, argsT⟩ := seedReplay_matched prepS prepT
    (by rw [copyArgs_observed x ax.live, copyArgs_observed y by_.live, posX, posY])
  have outerS := (frontS.append blocksS).append (LinkedReplay.fromScalar (updateFetch base) argsS)
  have outerT := (frontT.append blocksT).append (LinkedReplay.fromScalar (updateFetch base) argsT)
  have copyA := tailMemory left (outerS.keepsText left.image.stream codeS)
  have copyB : TailCopyMemory (base + 176#64) (logicalAuthority base t n extentT) (updateTailEntry q r) (m.bytes.size % 128) := by
    rw [size]
    exact tailMemory right (outerT.keepsText right.image.stream codeT)
  have lengths : l.length = r.length := by
    unfold l r
    rw [messageBlocks_length, messageBlocks_length]
    exact congrArg (fun n : Nat => n / 128) size
  have sources : p.regs.get .rbp = q.regs.get .rbp := by
    rw [show p.regs.get .rbp = _ from fx.source, show q.regs.get .rbp = _ from fy.source, inPtr, offset]
  have targets : p.regs.get .rbx = q.regs.get .rbx := fx.context.trans
    ((congrArg (fun p : Val => p - 264#64) sp).trans fy.context.symm)
  have matched : SeedCopyPublicMatch (updateTailEntry p l) (updateTailEntry q r) :=
    ⟨copyA.pc.trans copyB.pc.symm, ux.source.trans (ax.source.trans ((congrArg₂
      (fun (p : Val) (n : Nat) => p + (BitVec.ofNat 64 n <<< 7)) sources lengths).trans
      (by_.source.symm.trans vy.source.symm))), ux.dest.trans ((congrArg (fun p : Val => p + 72#64)
      (ax.context.trans (targets.trans by_.context.symm))).trans vy.dest.symm)⟩
  obtain ⟨_, _, copyS, copyT, copyBound⟩ := copyDone_linkedReplayPublic_count (m.bytes.size % 128)
    (copyPlacement copyA) (copyPlacement copyB) copyA.input copyB.input matched
  have convertS : copyDone (updateTailEntry p l) (m.bytes.size % 128) = callerUpdateBody s m := by
    change _ = copyDone _ ((p.regs.get .r12).toNat % 128)
    rw [show (p.regs.get .r12).toNat % 128 = _ from tailLength left]
  have convertT : copyDone (updateTailEntry q r) (m.bytes.size % 128) = callerUpdateBody t n := by
    change _ = copyDone _ ((q.regs.get .r12).toNat % 128)
    rw [show (q.regs.get .r12).toNat % 128 = _ from tailLength right, size]
  have copiedS := outerS.append (convertS ▸ LinkedReplay.fromScalar (updateFetch base) copyS)
  have copiedT := outerT.append (convertT ▸ LinkedReplay.fromScalar (updateFetch base) copyT)
  have retA := updateReturnMemory left (copiedS.keepsText left.image.stream codeS)
  have retB := updateReturnMemory right (copiedT.keepsText right.image.stream codeT)
  have cs := updateBody_control p l (callerUpdateData left)
  have ct := updateBody_control q r (callerUpdateData right)
  have restoredSP := cs.stack.trans (fx.stack.trans
     ((congrArg (fun p : Val => p - 328#64) sp).trans (fy.stack.symm.trans ct.stack.symm)))
  obtain ⟨_, retS, retT⟩ := seedReplay_matched (seedUpdate_returnFromMemory retA) (seedUpdate_returnFromMemory retB)
    (updateReturn_observed (retA.pc.trans retB.pc.symm) restoredSP retA.live retB.live)
  refine ⟨_, copiedS.append (LinkedReplay.fromScalar (updateFetch base) retS),
    copiedT.append (LinkedReplay.fromScalar (updateFetch base) retT), ?_⟩
  simp only [List.length_append, argsS.event_count, retS.event_count]
  have fixed : updateCopyArgsCode.length + updateRestoreCode.length ≤ 30 := by decide +kernel
  have rem := Nat.mod_lt m.bytes.size (by decide : 0 < 128)
  omega

end Crypto.SHA512OneShot.X86_64
