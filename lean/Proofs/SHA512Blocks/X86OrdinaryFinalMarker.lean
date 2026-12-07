import Proofs.SHA512Blocks.X86OrdinaryFinalCount
import Proofs.SHA512OneShot.X86ZeroPad

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority callerEnter caller_enter_execution entered_caller_state
  enteredCaller callerStack)
open Crypto.SHA512OneShot.X86_64 (mark_effect MarkerView ZeroInput)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentDataGrants_fromObservations observedDataGrants
  fragmentPlacement_fromText fragment_keepsOtherText callerEnter_granted)

private def markerEvents (pc context length : Val) : List Event :=
  [(pc, finalMarkerCode[0]!, []), (pc + 3#64, finalMarkerCode[1]!, []),
    (pc + 6#64, finalMarkerCode[2]!, []), (pc + 10#64, finalMarkerCode[3]!, [⟨false, context + 64#64, 8⟩]),
    (pc + 14#64, finalMarkerCode[4]!, []), (pc + 18#64, finalMarkerCode[5]!, [⟨true, context + 72#64 + (length &&& 127#64), 1⟩]),
    (pc + 23#64, finalMarkerCode[6]!, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem marker_observed (s : Cpu) (length : Val) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rdi + 64#64) = length) :
    blockObservation finalMarkerCode s = markerEvents s.rip (s.regs.get .rdi) length := by
  simp [blockObservation, finalMarkerCode, markerEvents, atBase, bufferIndex,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
    Scale.toVal, count, BitVec.add_assoc]

structure FinalMarkerMemory (base : Val) (auth : Authority) (s : Cpu) (length : Val) : Prop where
  text : loaded final base s
  code : CodeAuthority final base auth
  pc : s.rip = base + 14#64
  live : s.ms = none
  count : s.mem.readSize .q (s.regs.get .rdi + 64#64) = length
  read : ∀ j < 8, canonical (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j)
  write : canonical (s.regs.get .rdi + 72#64 + (length &&& 127#64)) = true ∧ auth.writable (s.regs.get .rdi + 72#64 + (length &&& 127#64))

set_option maxRecDepth 8192 in
theorem finalMarker_fromMemory {base auth s length} (entry : FinalMarkerMemory base auth s length) :
    RepairedFinalAccess base auth s finalMarkerCode := by
  have grants : observedDataGrants auth finalMarkerCode s := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [finalMarkerCode, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation finalMarkerCode s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [marker_observed s length entry.live entry.count] at listed
      change a ∈ [⟨false, s.regs.get .rdi + 64#64, 8⟩, ⟨true, s.regs.get .rdi + 72#64 + (length &&& 127#64), 1⟩] at listed
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      rcases listed with rfl | rfl
      · exact entry.read j fit
      · change j < 1 at fit
        have zero : j = 0 := by omega
        subst j
        simpa using entry.write
  exact fragmentPlacement_fromText (off := 14) (by decide +kernel) entry.pc entry.text entry.code grants
    (mark_effect s length entry.live entry.count).live

theorem markerIndex (m : ByteList) :
    ordinaryLength m &&& 127#64 = BitVec.ofNat 64 (tailLength m) := by
  apply BitVec.eq_of_toNat_eq
  rw [ordinaryLength, BitVec.toNat_and, BitVec.toNat_ofNat, show (127#64).toNat = 2^7-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  change m.bytes.size % 2^64 % 128 = (m.bytes.size % 128) % 2^64
  rw [Nat.mod_mod_of_dvd _ (by decide)]
  exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt m.bytes.size (by decide : 0 < 128); omega)).symm

structure OrdinaryFinalMarked (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  save : RepairedFinalAccess (base + 496#64) rights (arbitraryFinalEntry s (ordinaryLength m)) finalSaveCode
  mark : RepairedFinalAccess (base + 496#64) rights (finalSaved (arbitraryFinalEntry s (ordinaryLength m))) finalMarkerCode
  text : loaded final (base + 496#64) (finalMarked (arbitraryFinalEntry s (ordinaryLength m)))
  view : MarkerView (finalSaved (arbitraryFinalEntry s (ordinaryLength m)))
    (finalMarked (arbitraryFinalEntry s (ordinaryLength m))) (ordinaryLength m)
  cursor : (finalMarked (arbitraryFinalEntry s (ordinaryLength m))).rip = base + 496#64 + 40#64
  context : (finalMarked (arbitraryFinalEntry s (ordinaryLength m))).regs.get .rbx = s.regs.get .rsp - 264#64
  output : (finalMarked (arbitraryFinalEntry s (ordinaryLength m))).regs.get .rbp = s.regs.get .rsi
  stack : (finalMarked (arbitraryFinalEntry s (ordinaryLength m))).regs.get .rsp = s.regs.get .rsp - 328#64
  zero : ZeroInput (finalMarked (arbitraryFinalEntry s (ordinaryLength m))) (tailLength m + 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ordinaryFinalMarked {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : OrdinaryFinalMarked base (logicalAuthority base s m extent) s m := by
  let c := callMemory base s extent
  let rights := logicalAuthority base s m extent
  let f := arbitraryFinalEntry s (ordinaryLength m)
  let saved := finalSaved f
  let marked := finalMarked f
  let length := ordinaryLength m
  have site := ordinaryFinalDispatch caller
  have rules := codeAuthority caller final 496 (by decide +kernel)
  have entered : saved = enteredCaller f 8#64 4 := caller_enter_execution f 8#64 4 site.live
  have shape := entered_caller_state f 8#64 4
  have alive : saved.ms = none := by rw [entered, shape.1]; exact site.live
  have pc : saved.rip = base + 496#64 + 14#64 := by
    rw [entered, shape.2.1, show f.rip = _ from site.pc]
    rfl
  have context : saved.regs.get .rdi = s.regs.get .rsp - 264#64 := by
    rw [entered, shape.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
    exact site.context
  have output : saved.regs.get .rsi = s.regs.get .rsi := by
    rw [entered, shape.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
    exact site.output
  have stack : saved.regs.get .rsp = s.regs.get .rsp - 328#64 := by
    rw [entered, shape.2.2.1, Regs.get_set_same, callerStack, show f.regs.get .rsp = _ from site.stack,
      BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have pushed (i : Nat) (fit : i < 6) (p : Val)
      (hit : DataByte ⟨true, f.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p) :
      canonical p = true ∧ rights.writable p := by
    obtain ⟨j, small, address⟩ := hit
    change j < 8 at small
    subst p
    rw [show f.regs.get .rsp = _ from site.stack, ← show BitVec.ofNat 64 272 = 272#64 from rfl,
      BitVec.sub_sub, ← BitVec.ofNat_add, callerFrameAddress s _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := caller_region_contains_offset _ caller.memory.frameValid (1032 - (272 + 8 * (i + 1)) + j)
      (by change 1032 - (272 + 8 * (i + 1)) + j < 1032; omega)
    exact ⟨caller.canonical _ (.inr (.inr inside)), .inr inside⟩
  have save : RepairedFinalAccess (base + 496#64) rights f finalSaveCode :=
    fragmentPlacement_fromText (show checkedFragment seedDecode final 0 finalSaveCode = true by decide +kernel)
      (by simpa only [show (BitVec.ofNat 64 0 : Val) = 0#64 from rfl, BitVec.add_zero] using site.pc)
      site.text rules (callerEnter_granted 8#64 4 site.live pushed) alive
  have count := ordinaryFinalCount caller
  have read (j : Nat) (fits : j < 8) : canonical (saved.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) = true ∧
      rights.readable (saved.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) := by
    rw [context, callerFrameAddress s 264 (by decide), BitVec.add_assoc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 768 = 768#64 from rfl, ← show BitVec.ofNat 64 64 = 64#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have inside := caller_region_contains_offset _ caller.memory.frameValid (768 + (64 + j))
      (by change 768 + (64 + j) < 1032; omega)
    exact ⟨caller.canonical _ (.inr (.inr inside)), .inl (.inr (.inr (.inl inside)))⟩
  have write : canonical (saved.regs.get .rdi + 72#64 + (length &&& 127#64)) = true ∧
      rights.writable (saved.regs.get .rdi + 72#64 + (length &&& 127#64)) := by
    rw [context, callerFrameAddress s 264 (by decide), show length &&& 127#64 = _ from markerIndex m,
      BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 768 = 768#64 from rfl,
      ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have small : tailLength m < 128 := Nat.mod_lt _ (by decide)
    have inside := caller_region_contains_offset _ caller.memory.frameValid (768 + (72 + tailLength m))
      (by change 768 + (72 + tailLength m) < 1032; omega)
    exact ⟨caller.canonical _ (.inr (.inr inside)), .inr inside⟩
  have savedText := fragment_keepsOtherText save rules site.text
  have mark := finalMarker_fromMemory (show FinalMarkerMemory (base + 496#64) rights saved length from
    ⟨savedText, rules, pc, alive, count, read, write⟩)
  have marker := mark_effect saved length alive count
  have markedAt : marked.rip = base + 496#64 + 40#64 := by
    rw [show marked.rip = _ from marker.cursor, pc, BitVec.add_assoc]
    rfl
  have start : marked.regs.get .rcx = BitVec.ofNat 64 (tailLength m + 1) := by
    rw [show marked.regs.get .rcx = _ from marker.index, show length &&& 127#64 = _ from markerIndex m,
      BitVec.ofNat_add]
  have head : canonical marked.rip = true := by
    rw [markedAt]
    exact (rules.code 40 (by decide +kernel)).1
  have close : canonical (marked.rip + 19#64) = true := by
    rw [markedAt, BitVec.add_assoc]
    exact (rules.code 59 (by decide +kernel)).1
  exact ⟨save, mark, fragment_keepsOtherText mark rules savedText, marker, markedAt,
    marker.context.trans context, marker.output.trans output, marker.stack.trans stack,
    ⟨start, marker.live, head, close⟩⟩

end Crypto.SHA512Blocks.X86_64.Caller
