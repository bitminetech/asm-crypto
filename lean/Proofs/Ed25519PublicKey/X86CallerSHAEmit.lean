import Proofs.Ed25519PublicKey.X86SHAEmitAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Reference.SHA512Block (hashSeed compress seedBlock initial)

private theorem fromStack {base off : Val} {disp n : Nat} (addr : off = base + BitVec.ofNat 64 disp)
    (fit : disp + n ≤ 1416) (perm : Val → Prop) (granted : ∀ i < 1416, perm (base + BitVec.ofNat 64 i)) :
    ∀ i < n, perm (off + BitVec.ofNat 64 i) := by
  intro i bound
  rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact granted _ (by omega)

theorem digestOutputSeparate {s : Cpu} {sp : Val}
    (src : s.regs.get .rbx = sp - 648#64) (dst : s.regs.get .rbp = sp - 248#64)
    (i j : Fin 8) : 64 ≤ (digestAddress s i.val + BitVec.ofNat 64 j.val - s.regs.get .rbp).toNat := by
  rw [digestAddress, src, dst, BitVec.sub_eq_add_neg sp 648#64, BitVec.sub_eq_add_neg sp 248#64]
  have cancel (a b c : Val) : a + b - (a + c) = b - c := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      a + b = b + a := BitVec.add_comm _ _
      _ = ((b - c) + c) + a := by rw [BitVec.sub_add_cancel]
      _ = _ := by ac_rfl
  rw [BitVec.add_assoc sp, BitVec.add_assoc sp, cancel]
  exact (show ∀ i j : Fin 8, 64 ≤
    ((-648#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (-248#64)).toNat by decide +kernel) i j

structure SHAEmitResult (windows : Bool) (base : Val) (auth : Authority) (s out : Cpu)
    (seed : Vector UInt8 32) : Prop where
  path : LinkedPath windows base auth s out
  bytes : ∀ i : Fin 64, out.mem.read (s.regs.get .rsp - 248#64 + BitVec.ofNat 64 i.val) =
    (hashSeed seed)[i.val].toBitVec
  stack : out.regs.get .rsp = s.regs.get .rsp - 712#64
  live : out.ms = none

abbrev CallerSHASeedEmit (windows : Bool) (base : Val) (auth : Authority) (s final : Cpu)
    (seed : Vector UInt8 32) : Prop :=
  SHAEmitResult windows base auth s (finalDigestStored final) seed

set_option maxRecDepth 8192 in
private theorem emitSHAResult {windows base auth s done seed}
    (prefixRun : LinkedPath windows base auth s done)
    (memory : SHAEmitMemory (imageBase windows base .shaFinal) auth done)
    (src : done.regs.get .rbx = s.regs.get .rsp - 648#64)
    (dst : done.regs.get .rbp = s.regs.get .rsp - 248#64)
    (sp : done.regs.get .rsp = s.regs.get .rsp - 712#64)
    (digest : ∀ i : Fin 8, done.mem.readSize .q (digestAddress done i.val) =
      (compress (seedBlock seed) initial).words.get i) :
    SHAEmitResult windows base auth s (run finalEmitCode done) seed := by
  have emit := seedSHAEmit_fromMemory memory
  have after := LinkedPath.fromScalar (windows := windows) (base := base) (routine := .shaFinal)
    (fun _ => rfl) (SeedPath.fragment emit)
  have separate := digestOutputSeparate src dst
  have written := finalEmit_effect done memory.live separate
  refine ⟨prefixRun.trans after, fun i => ?_, written.stack.trans sp, written.live⟩
  rw [← dst]
  exact finalEmit_reference done memory.live separate _ digest i

set_option maxRecDepth 8192 in
private theorem callerSHAEmitMemory {windows base auth s done}
    (path : LinkedPath windows base auth s done)
    (pc : done.rip = imageBase windows base .shaFinal + 156#64)
    (src : done.regs.get .rbx = s.regs.get .rsp - 648#64)
    (dst : done.regs.get .rbp = s.regs.get .rsp - 248#64)
    (live : done.ms = none)
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (stackWrite : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (code : Crypto.Poly1305.X86_64.CodeAuthority finalImage (imageBase windows base .shaFinal) auth)
    (bytes : loaded finalImage (imageBase windows base .shaFinal) s) :
    SHAEmitMemory (imageBase windows base .shaFinal) auth done := by
  let addr := imageBase windows base .shaFinal
  let frame := s.regs.get .rsp - 1416#64
  have srcOff : done.regs.get .rbx = frame + BitVec.ofNat 64 768 := by
    rw [src]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have dstOff : done.regs.get .rbp = frame + BitVec.ofNat 64 1168 := by
    rw [dst]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨events, prior⟩ := path
  exact
    ⟨pc, live, prior.keepsText bytes code, code,
      fromStack srcOff (by decide) (fun p => canonical p = true ∧ auth.readable p) stackRead,
      fromStack dstOff (by decide) (fun p => canonical p = true ∧ auth.writable p) stackWrite⟩

private theorem emitDigestSource {windows base auth s final seed}
    (stage : CallerSHASeedCompression windows base auth s final seed)
    (source : (finalCompressed final).regs.get .rbx = final.regs.get .rdi) (i : Fin 8) :
    (finalCompressed final).mem.readSize .q (digestAddress (finalCompressed final) i.val) =
      (compress (seedBlock seed) initial).words.get i := by
  rw [digestAddress, source]
  exact stage.digest i

attribute [local irreducible] finalCompressed finalDigestStored

structure CallerSHAEmitRegisters (s final done : Cpu) : Prop where
  source : done.regs.get .rbx = final.regs.get .rdi
  sourceStack : done.regs.get .rbx = s.regs.get .rsp - 648#64
  destination : done.regs.get .rbp = s.regs.get .rsp - 248#64
  stack : done.regs.get .rsp = s.regs.get .rsp - 712#64
  live : done.ms = none

structure CallerSHAEmitPrefix (base : Val) (auth : Authority) (s final : Cpu)
    (seed : Vector UInt8 32) : Prop where
  ready : CallerSHAZeroPad base auth final seed
  dispatch : SHAFinalCompressorDispatch base auth final
  ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64
  blockStack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64
  source : final.regs.get .rdi = s.regs.get .rsp - 648#64
  finalStack : final.regs.get .rsp = s.regs.get .rsp - 656#64
  target : final.regs.get .rsi = s.regs.get .rsp - 248#64

set_option maxRecDepth 8192 in
theorem callerSHAEmitPrefix {windows base auth s seed}
    (caller : CallerSHACompressorMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (pad : ∀ j, 32 ≤ j → j < 128 → canonical ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j))
    (iv : CallerSHAInitialWords windows base auth s)
    (run : CallerSHASeedCompression windows base auth s
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed) :
    let final := wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))
    CallerSHAEmitPrefix (imageBase windows base .shaFinal) auth s final seed := by
  let final := wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))
  let addr := imageBase windows base .shaFinal
  have finalizer := publicKeySHA_finalDispatch caller.final seedData geometry
  have entry := publicKeySHA_compressorEntry caller seedData geometry pad
  have facts := publicKeySHA_finalEnteredFacts caller.final seedData geometry iv
  have ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64 := by
    rw [run.context, finalizer.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64 := by
    rw [entry.stack, finalizer.stack, BitVec.sub_sub]
    rfl
  have ready : CallerSHAZeroPad addr auth final seed := by
    change CallerSHAZeroPad (imageBase windows base .shaFinal) auth _ seed
    rw [← (wrapperOffsets windows base).2.2.1]
    exact publicKeySHA_zeroPadMemory caller.final seedData geometry pad
  exact ⟨ready, entry.dispatch, ctx, stack, run.context, finalizer.stack, facts.output⟩

set_option maxRecDepth 8192 in
theorem callerSHAEmitRegisters {base auth s final seed}
    (entered : CallerSHAEmitPrefix base auth s final seed)
    (input : OneBlockData (finalBlockEntry final)) :
    CallerSHAEmitRegisters s final (finalCompressed final) := by
  obtain ⟨src, dst, sp, live⟩ :=
    seedSHAFinalEmit_registers entered.ready entered.dispatch input entered.ctx entered.blockStack
  refine ⟨src, src.trans entered.source, dst.trans entered.target, ?_, live⟩
  exact sp.trans (by rw [entered.finalStack, BitVec.sub_sub]; rfl)

attribute [local irreducible] blockReturned finalBlockEntry wrapperFinalEntry expandSHAEntry publicExpandEntry

set_option maxRecDepth 8192 in
theorem publicKeySHA_emitFromCompressionWithMemory {windows base auth s seed}
    (caller : CallerSHACompressorMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (pad : ∀ j, 32 ≤ j → j < 128 → canonical ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j))
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (stackWrite : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (iv : CallerSHAInitialWords windows base auth s)
    (run : CallerSHASeedCompression windows base auth s
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed) :
    let final := wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))
    CallerSHASeedEmit windows base auth s final seed ∧
      SHAEmitMemory (imageBase windows base .shaFinal) auth (finalCompressed final) := by
  let final := wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))
  let done := finalCompressed final
  let addr := imageBase windows base .shaFinal
  have before := callerSHAEmitPrefix caller seedData geometry pad iv run
  have readyRegs := callerSHAEmitRegisters before run.block.link.data
  have code : Crypto.Poly1305.X86_64.CodeAuthority finalImage addr auth := by
    change Crypto.Poly1305.X86_64.CodeAuthority finalImage (imageBase windows base .shaFinal) auth
    rw [← (wrapperOffsets windows base).2.2.1]
    exact caller.final.finalCode
  have bytes : loaded finalImage addr s := by
    change loaded finalImage (imageBase windows base .shaFinal) s
    rw [← (wrapperOffsets windows base).2.2.1]
    exact caller.final.finalBytes
  have path : LinkedPath windows base auth s done := by
    unfold done finalCompressed
    exact run.block.out
  have pc : done.rip = addr + 156#64 := by
    unfold done finalCompressed
    exact run.block.returnPC
  have memory := callerSHAEmitMemory path pc readyRegs.sourceStack readyRegs.destination readyRegs.live
    stackRead stackWrite code bytes
  unfold CallerSHASeedEmit finalDigestStored
  exact ⟨emitSHAResult path memory readyRegs.sourceStack readyRegs.destination readyRegs.stack
    (emitDigestSource run readyRegs.source), memory⟩

set_option maxRecDepth 8192 in
theorem publicKeySHA_emitFromCompression {windows base auth s seed}
    (caller : CallerSHACompressorMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (pad : ∀ j, 32 ≤ j → j < 128 → canonical ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j))
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (stackWrite : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (iv : CallerSHAInitialWords windows base auth s)
    (run : CallerSHASeedCompression windows base auth s
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed) :
    CallerSHASeedEmit windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed :=
  (publicKeySHA_emitFromCompressionWithMemory caller seedData geometry pad stackRead stackWrite iv run).1

end Crypto.Ed25519.PublicKey.X86_64
