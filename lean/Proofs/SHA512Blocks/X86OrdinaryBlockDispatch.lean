import Proofs.SHA512Blocks.X86OrdinaryUpdateGate

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants)

theorem fullBuffers_effect (s : Cpu) (live : s.ms = none) :
    let out := run fullBuffers s
    out.rip = s.rip + 16#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rbx ∧ out.regs.get .rsi = s.regs.get .rbp ∧
      out.regs.get .rdx = s.regs.get .rdx ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [fullBuffers, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, Flags.shiftCount, BitVec.add_assoc]

theorem countArgs_effect (s : Cpu) (live : s.ms = none) :
    let out := fullCall s
    out.rip = s.rip + 7#64 ∧ out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsi = s.regs.get .rsi ∧
      out.mem = s.mem.writeSize .q (s.regs.get .rsp) (s.regs.get .rdx) := by
  simp (config := {decide := true}) [fullCall, fullArgs, storeCount, pointCount,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
    Cpu.getReg, Cpu.writeMem, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
    Ea.addr, Ea.offset, BitVec.add_assoc]

structure OrdinaryBlockDispatch (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  buffers : RepairedUpdateAccess (base + 176#64) rights (noBlocks (updateEntry s)) fullBuffers
  args : RepairedUpdateAccess (base + 176#64) rights (fullPrepared (updateEntry s)) fullArgs
  call : SeedCallPlacement update (base + 176#64) rights (fullCall (fullPrepared (updateEntry s))) 173 430#64
  pc : (compressorEntry (updateEntry s)).rip = base + 784#64
  stack : (compressorEntry (updateEntry s)).regs.get .rsp = s.regs.get .rsp - 336#64
  context : (compressorEntry (updateEntry s)).regs.get .rdi = s.regs.get .rsp - 264#64
  payload : (compressorEntry (updateEntry s)).regs.get .rsi = s.regs.get .rdi + BitVec.ofNat 64 m.offset
  countPointer : (compressorEntry (updateEntry s)).regs.get .rdx = s.regs.get .rsp - 328#64
  countValue : (compressorEntry (updateEntry s)).mem.readSize .q
    ((compressorEntry (updateEntry s)).regs.get .rdx) = blockCount (updateEntry s)
  live : (compressorEntry (updateEntry s)).ms = none

set_option maxRecDepth 8192 in
theorem ordinaryBlockDispatch {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64) :
    OrdinaryBlockDispatch base (logicalAuthority base s m extent) s m := by
  let rights := logicalAuthority base s m extent
  let g := noBlocks (updateEntry s)
  let middle := fullPrepared (updateEntry s)
  let call := fullCall middle
  have stage := ordinaryUpdateGate caller
  have text := codeAuthority caller update 176 (by decide +kernel)
  have gLoc : g.rip = base + 176#64 + 150#64 := by
    rw [show g.rip = _ from stage.pc, if_neg nonzero, BitVec.add_assoc]
    rfl
  have buffers := fullBuffers_effect g stage.running
  have middleLive : middle.ms = none := buffers.2.1
  have middleSP : middle.regs.get .rsp = s.regs.get .rsp - 328#64 := buffers.2.2.1.trans stage.stack
  have middlePC : middle.rip = base + 176#64 + 166#64 := by rw [show middle.rip = _ from buffers.1, gLoc, BitVec.add_assoc]; rfl
  have noData : observedDataGrants rights fullBuffers g := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have prep : RepairedUpdateAccess (base + 176#64) rights g fullBuffers :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 150 fullBuffers = true by decide +kernel)
      gLoc stage.text text noData middleLive
  have args := dynamic_count_prepared middle middleLive
  have argumentEffects := countArgs_effect middle middleLive
  have ready : call.rip = base + 176#64 + 173#64 := by
    rw [show call.rip = _ from argumentEffects.1, middlePC, BitVec.add_assoc]; rfl
  have writable (n : Nat) (fit : n < 8) (slot : Val) (whereAt : slot = s.regs.get .rsp - 328#64 ∨ slot = s.regs.get .rsp - 336#64) :
      canonical (slot + BitVec.ofNat 64 n) = true ∧ rights.writable (slot + BitVec.ofNat 64 n) := by
    have helper (k : Nat) (fits : 8 ≤ k) (allowed : k ≤ 1032) :
        canonical (s.regs.get .rsp - BitVec.ofNat 64 k + BitVec.ofNat 64 n) = true ∧
          rights.writable (s.regs.get .rsp - BitVec.ofNat 64 k + BitVec.ofNat 64 n) := by
      rw [callerFrameAddress _ _ allowed, BitVec.add_assoc, ← BitVec.ofNat_add]
      have inside := caller_region_contains_offset (callMemory base s extent).frame caller.memory.frameValid
        (1032 - k + n) (by change 1032 - k + n < 1032; omega)
      exact ⟨caller.canonical _ (.inr (.inr inside)), .inr inside⟩
    rcases whereAt with rfl | rfl
    · exact helper 328 (by decide) (by decide)
    · exact helper 336 (by decide) (by decide)
  have writes : observedDataGrants rights fullArgs middle := by
    have seen : Crypto.BlsFpNeg.X86_64.localAccesses middle (storeCount (.reg .rdx)) =
        some [⟨true, middle.regs.get .rsp, 8⟩] := by
      simp [storeCount, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Ea.addr, Ea.offset, Cpu.getReg, BitVec.add_zero]
    refine ⟨⟨[⟨true, middle.regs.get .rsp, 8⟩], seen, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
    intro a here p byte
    rw [List.mem_singleton] at here
    subst a
    obtain ⟨n, fit, eq⟩ := byte
    change n < 8 at fit
    subst p
    exact writable n fit _ (.inl middleSP)
  have middleText := fragment_keepsOtherText prep text stage.text
  have stores : RepairedUpdateAccess (base + 176#64) rights middle fullArgs :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 166 fullArgs = true by decide +kernel)
      middlePC middleText text writes args.2.2.2
  have target : call.rip + 5#64 + 430#64 = base + 784#64 := by rw [ready]; simp only [BitVec.add_assoc]; rfl
  have targetCode := codeAuthority caller Crypto.SHA512Blocks.Image.X86_64 784 (by decide +kernel)
  have after : call.regs.get .rsp - 8#64 = s.regs.get .rsp - 336#64 := by
    rw [show call.regs.get .rsp = _ from args.2.2.1, middleSP, BitVec.sub_sub]
    rfl
  have admissible : SeedCallPlacement update (base + 176#64) rights call 173 430#64 := by
    refine ⟨ready, fragment_keepsOtherText stores text middleText, args.2.2.2, ⟨?_, ?_⟩, ?_⟩
    · rintro p ⟨n, fit, eq⟩
      change n < 5 at fit
      subst p
      rw [ready, BitVec.add_assoc, ← BitVec.ofNat_add]
      have bytes : 178 ≤ Crypto.Keccak256.byteLength update := by decide +kernel
      exact text.code (173 + n) (by omega)
    · intro a used p byte
      unfold seedCallAccess at used
      rw [List.mem_singleton] at used
      subst a
      obtain ⟨n, fit, eq⟩ := byte
      subst p
      exact writable n fit _ (.inr after)
    · rw [target]
      simpa using (targetCode.code 0 (by decide +kernel)).1
  have jump := machineSeedCall_replays seedDecode update (base + 176#64) rights call 173 430#64
    (by decide) fullDecode.2.2.2 admissible
  have effects := call_operands call 430#64 admissible.live admissible.canonical
  have counted := fullCount middle middleLive admissible.canonical
  exact ⟨prep, stores, admissible, jump.pc.trans target, jump.stack.trans after,
    effects.1.trans (argumentEffects.2.1.trans (buffers.2.2.2.1.trans stage.context)),
    effects.2.1.trans (argumentEffects.2.2.1.trans (buffers.2.2.2.2.1.trans stage.source)),
    counted.1.trans middleSP, counted.2.trans buffers.2.2.2.2.2.1, jump.live⟩

end Crypto.SHA512Blocks.X86_64.Caller
