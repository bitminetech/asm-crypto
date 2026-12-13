import Proofs.X86_64.SHAPaddingReference

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout
open Crypto.ARM64.Imported (paddingBlockCount address_delta)

def stackBuffer (s : Cpu) : Val := s.regs.get .rsp - 0x88
def payloadAddress (s : Cpu) : Val := s.regs.get .rdi + s.mem.readSize .q (s.regs.get .rdi + 8)

private theorem distinctFromFrame (p sp : Val) (i : Nat) (hi : i < 128)
    (outside : 128 ≤ (p - sp).toNat) : p ≠ sp + BitVec.ofNat 64 i := by
  intro eq
  rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at outside
  omega

structure NativeEntry (base : Val) (s : Cpu) (data : ByteArray) : Prop where
  code : ImageLoaded base s
  live : s.stopped = false
  pc : s.rip = base
  size : (s.mem.readSize .q (s.regs.get .rdi + 16)).toNat = data.size
  limit : data.size < 2 ^ 61
  baseAligned : base.toNat % 16 = 0
  stackAligned : (stackBuffer s).toNat % 16 = 0
  codeFrame : ∀ j, j < image.size → 128 ≤ (base + BitVec.ofNat 64 j - stackBuffer s).toNat
  payloadFrame : ∀ i : Fin data.size, 128 ≤ (payloadAddress s + BitVec.ofNat 64 i.val - stackBuffer s).toNat
  input : ∀ i : Fin data.size, s.mem.read (payloadAddress s + BitVec.ofNat 64 i.val) =
    (data.get! i.val).toBitVec
  codeOutput : ∀ k, k < image.size → ∀ j, j < 32 →
    base + BitVec.ofNat 64 k ≠ s.regs.get .rsi + BitVec.ofNat 64 j
  returnOutput : ∀ k, k < 8 → ∀ j, j < 32 →
    s.regs.get .rsp + BitVec.ofNat 64 k ≠ s.regs.get .rsi + BitVec.ofNat 64 j
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  copyExit : canonical (base + 0x73) = true
  copyBack : canonical (base + 0x60) = true
  shortPadding : canonical (base + 0x88) = true
  blockExit : canonical (base + 0x37c) = true
  blockBack : canonical (base + 0xd1) = true
  serialize : canonical (base + 0x38f) = true

def paddingCode (data : ByteArray) : List Instr :=
  let r := data.size % 64
  entryInstructions ++ zeroPaddingInstructions ++ lengthInstrs prepareLength ++
    copyPrefixCode r ++ copyTestCode ++ suffixCode r

structure PaddingReady (base : Val) (s pad : Cpu) (data : ByteArray) : Prop where
  code : ImageLoaded base pad
  live : pad.stopped = false
  pc : pad.rip = base + 0x9b
  stack : pad.regs.get .rsp = stackBuffer s
  dst : pad.regs.get .rsi = s.regs.get .rsi
  payload : pad.regs.get .rdx = payloadAddress s
  count : pad.regs.get .r8 = BitVec.ofNat 64 (data.size / 64)
  phase : pad.regs.get .r11 = BitVec.ofNat 64 (paddingBlockCount data)
  indexAligned : (pad.regs.get .rax).toNat % 16 = 0
  saved : ∀ reg, ShouldPreserve reg → pad.regs.get reg = s.regs.get reg
  frame : ∀ p, 128 ≤ (p - stackBuffer s).toNat → pad.mem.read p = s.mem.read p
  bytes : ∀ i : Fin (64 * paddingBlockCount data),
    pad.mem.read (pad.regs.get .rsp + BitVec.ofNat 64 i.val) =
      ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
theorem padding_loaded (base : Val) (s : Cpu) (data : ByteArray) (entry : NativeEntry base s data) :
    ∃ pad, LoadedSteps base (paddingCode data) s pad ∧ PaddingReady base s pad data := by
  let r := data.size % 64
  have small : r < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨h, headRun, hLive, hPc, hMem, _, hRegs⟩ := header_loaded base s entry.code entry.live entry.pc
  have hCode : ImageLoaded base h := by intro j hj; rw [hMem]; exact entry.code j hj
  have hStack : h.regs.get .rsp = stackBuffer s := by simp [hRegs, stackBuffer, Regs.get_set_ne]
  obtain ⟨z, zeroRun, zLive, zPc, zRegs, zBytes, zFrame⟩ := zero_padding_loaded base h hCode hLive hPc
    (by rw [hStack]; exact entry.stackAligned)
    (fun k hk j hj => by rw [hStack]; exact distinctFromFrame _ _ j hj (entry.codeFrame k hk))
  have zStack : z.regs.get .rsp = stackBuffer s := by rw [zRegs, hStack]
  have zOutside (p : Val) (outside : 128 ≤ (p - stackBuffer s).toNat) :
      z.mem.read p = s.mem.read p := by
    rw [zFrame p (fun j hj => by rw [hStack]; exact distinctFromFrame p _ j hj outside), hMem]
  have zCode : ImageLoaded base z := fun j hj => (zOutside _ (entry.codeFrame j hj)).trans (entry.code j hj)
  obtain ⟨a, lenRun, aLive, aPc, aMem, aRegs⟩ := padding_length_loaded base z zCode zLive zPc
  have aStack : a.regs.get .rsp = stackBuffer s := by simp [aRegs, Regs.get_set_ne, zStack]
  have size : (z.regs.get .rcx).toNat = data.size := by
    rw [zRegs, hRegs]
    simpa [Regs.get_set_ne] using entry.size
  have aPayload : a.regs.get .rdx = payloadAddress s := by
    simp [aRegs, zRegs, hRegs, payloadAddress, Regs.get_set_ne]
  have aDst : a.regs.get .rsi = s.regs.get .rsi := by simp [aRegs, zRegs, hRegs, Regs.get_set_ne]
  have aSize : (a.regs.get .rcx).toNat = data.size := by simp [aRegs, Regs.get_set_ne, size]
  have aCount : a.regs.get .r8 = BitVec.ofNat 64 (data.size / 64) := by simp [aRegs, Regs.get_set_ne, size]
  have aTail : a.regs.get .r10 = payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64) := by
    simp [aRegs, zRegs, hRegs, payloadAddress, Regs.get_set_ne, size]
    exact congrArg (fun n : Nat => BitVec.ofNat 64 (n / 64 * 64)) entry.size
  have aRem : (a.regs.get .r9).toNat = r := by
    simp [aRegs, Regs.get_set_ne, size, r]
    omega
  have aCode : ImageLoaded base a := by intro j hj; rw [aMem]; exact zCode j hj
  have aIndex : a.regs.get .rax = 0 := by simp [aRegs]
  have validTail (j : Nat) (hj : j < r) : data.size / 64 * 64 + j < data.size := by dsimp [r] at hj; omega
  have tailAddress (j : Nat) :
      a.regs.get .r10 + BitVec.ofNat 64 j =
        payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64 + j) := by
    rw [aTail, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨c, copyRun, cPc, copy⟩ := tail_copy_loaded base a aLive aPc aCode aIndex
    ⟨entry.copyExit, entry.copyBack⟩ r aRem small
    (fun j hj => by unfold padBase; rw [aStack]; exact Nat.le_trans (by decide) (entry.codeFrame j hj))
    (fun j hj => by
      unfold padBase
      rw [aStack, tailAddress]
      exact Nat.le_trans (by decide) (entry.payloadFrame ⟨_, validTail j hj⟩))
  have cStack : c.regs.get .rsp = stackBuffer s := (copy.regs _ (by decide) (by decide)).trans aStack
  have cDst : c.regs.get .rsi = s.regs.get .rsi := (copy.regs _ (by decide) (by decide)).trans aDst
  have cPayload : c.regs.get .rdx = payloadAddress s := (copy.regs _ (by decide) (by decide)).trans aPayload
  have cCount : c.regs.get .r8 = BitVec.ofNat 64 (data.size / 64) :=
    (copy.regs _ (by decide) (by decide)).trans aCount
  have cSize : (c.regs.get .rcx).toNat = data.size := by rw [copy.regs _ (by decide) (by decide), aSize]
  have cSaved (reg : GPR) (saved : ShouldPreserve reg) : c.regs.get reg = s.regs.get reg := by
    rcases saved with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [copy.regs _ (by decide) (by decide)] <;>
      simp [aRegs, zRegs, hRegs, Regs.get_set_ne]
  have cRem : (c.regs.get .r9).toNat = r := by rw [copy.regs _ (by decide) (by decide), aRem]
  have cOutside (p : Val) (outside : 128 ≤ (p - stackBuffer s).toNat) :
      c.mem.read p = s.mem.read p := by
    rw [copy.frame p (by unfold padBase; rw [aStack]; omega), aMem]
    exact zOutside p outside
  have cCode : ImageLoaded base c := fun j hj => (cOutside _ (entry.codeFrame j hj)).trans (entry.code j hj)
  have tailBytes (i : Fin 128) :
      c.mem.read (padBase c + BitVec.ofNat 64 i.val) =
        if i.val < r then (data.get! (data.size / 64 * 64 + i.val)).toBitVec else 0 := by
    have address : padBase c = padBase a := by unfold padBase; rw [cStack, aStack]
    rw [address]
    by_cases hi : i.val < r
    · rw [if_pos hi, copy.bytes _ hi, tailAddress, aMem,
        zOutside _ (entry.payloadFrame ⟨_, validTail _ hi⟩)]
      exact entry.input ⟨_, validTail _ hi⟩
    · rw [if_neg hi, copy.frame _ (by
          rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          omega), aMem]
      unfold padBase
      rw [aStack, ← hStack]
      exact zBytes i
  obtain ⟨pad, suffixRun, suffix⟩ := padding_suffix_loaded base c r copy.live cPc cCode cRem small
    entry.shortPadding (fun j hj => by rw [cStack]; exact entry.codeFrame j hj)
  have padStack : pad.regs.get .rsp = stackBuffer s := suffix.stack.trans cStack
  have frame (p : Val) (outside : 128 ≤ (p - stackBuffer s).toNat) :
      pad.mem.read p = s.mem.read p := by
    rw [suffix.mem, suffix_frame c r small p (by unfold padBase; rw [cStack]; exact outside)]
    exact cOutside p outside
  refine ⟨pad, by simpa only [paddingCode, List.append_assoc] using
    headRun.append (zeroRun.append (lenRun.append (copyRun.append suffixRun))),
    ⟨fun j hj => (frame _ (entry.codeFrame j hj)).trans (entry.code j hj),
      suffix.live, suffix.pc, padStack, suffix.dst.trans cDst, suffix.payload.trans cPayload,
      suffix.blocks.trans cCount, suffix.padding, ?_,
      fun reg h => (suffix.saved reg h).trans (cSaved reg h), frame, ?_⟩⟩
  · rw [suffix.index]
    by_cases h : r < 56 <;> simp only [padBlocks, h, if_true, if_false] <;> decide
  · intro i
    rw [padStack, ← cStack, suffix.mem]
    exact padding_byte_reference c data cSize tailBytes i


theorem padding_data_footprint {base s out events data}
    (run : ObservedSteps base (paddingCode data) s out events)
    (entry : NativeEntry base s data) :
    BoundedAccesses
      (fun p => Span (s.regs.get .rdi + 8) 16 p ∨ Span (payloadAddress s) data.size p)
      (Span (stackBuffer s) 128) events := by
  let r := data.size % 64
  have small : r < 64 := Nat.mod_lt _ (by decide)
  change ObservedSteps base (entryInstructions ++ zeroPaddingInstructions ++ lengthInstrs prepareLength ++
    copyPrefixCode r ++ copyTestCode ++ suffixCode r) s out events at run
  simp only [List.append_assoc] at run
  obtain ⟨h,x1,more,rfl,headRun,rest⟩ := run.splitAt
  obtain ⟨z,x2,more,rfl,zeroRun,rest⟩ := rest.splitAt
  obtain ⟨a,x3,more,rfl,lenRun,rest⟩ := rest.splitAt
  obtain ⟨w,x4,more,rfl,copyRun,rest⟩ := rest.splitAt
  obtain ⟨c,x5,x6,rfl,gateRun,suffixRun⟩ := rest.splitAt
  obtain ⟨computed, head, hLive, hPc, hMem, _, hRegs⟩ :=
    header_loaded base s entry.code entry.live entry.pc
  obtain rfl := headRun.toLoaded.unique head
  have hCode : ImageLoaded base h := fun j hj => by rw [hMem]; exact entry.code j hj
  have hStack : h.regs.get .rsp = stackBuffer s := by simp [hRegs, stackBuffer, Regs.get_set_ne]
  have hAligned : (h.regs.get .rsp).toNat % 16 = 0 := by rw [hStack]; exact entry.stackAligned
  obtain ⟨computed, zero, zLive, zPc, zRegs, _, zFrame⟩ :=
    zero_padding_loaded base h hCode hLive hPc hAligned
      (fun k hk j hj => by rw [hStack]; exact distinctFromFrame _ _ j hj (entry.codeFrame k hk))
  obtain rfl := zeroRun.toLoaded.unique zero
  have zStack : z.regs.get .rsp = stackBuffer s := by rw [zRegs, hStack]
  have zOutside (p : Val) (outside : 128 ≤ (p - stackBuffer s).toNat) :
      z.mem.read p = s.mem.read p := by
    rw [zFrame p (fun j hj => by rw [hStack]; exact distinctFromFrame p _ j hj outside), hMem]
  have zCode : ImageLoaded base z := fun j hj => (zOutside _ (entry.codeFrame j hj)).trans (entry.code j hj)
  obtain ⟨computed, len, aLive, aPc, aMem, aRegs⟩ := padding_length_loaded base z zCode zLive zPc
  obtain rfl := lenRun.toLoaded.unique len
  have aStack : a.regs.get .rsp = stackBuffer s := by simp [aRegs, Regs.get_set_ne, zStack]
  have size : (z.regs.get .rcx).toNat = data.size := by
    rw [zRegs, hRegs]
    simpa [Regs.get_set_ne] using entry.size
  have aRem : (a.regs.get .r9).toNat = r := by
    simp [aRegs, Regs.get_set_ne, size, r]
    omega
  have aTail : a.regs.get .r10 = payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64) := by
    simp [aRegs, zRegs, hRegs, payloadAddress, Regs.get_set_ne, size]
    exact congrArg (fun n : Nat => BitVec.ofNat 64 (n / 64 * 64)) entry.size
  have aCode : ImageLoaded base a := fun j hj => by rw [aMem]; exact zCode j hj
  have aIndex : a.regs.get .rax = 0 := by simp [aRegs]
  have validTail (j : Nat) (hj : j < r) : data.size / 64 * 64 + j < data.size := by dsimp [r] at hj; omega
  have tailAddress (j : Nat) :
      a.regs.get .r10 + BitVec.ofNat 64 j =
        payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64 + j) := by
    rw [aTail, BitVec.add_assoc, ← BitVec.ofNat_add]
  have tailSep (j : Nat) (hj : j < image.size) :
      64 ≤ (base + BitVec.ofNat 64 j - padBase a).toNat := by
    unfold padBase
    rw [aStack]
    exact Nat.le_trans (by decide) (entry.codeFrame j hj)
  have tailSrc (j : Nat) (hj : j < r) :
      64 ≤ (a.regs.get .r10 + BitVec.ofNat 64 j - padBase a).toNat := by
    unfold padBase
    rw [aStack, tailAddress]
    exact Nat.le_trans (by decide) (entry.payloadFrame ⟨_, validTail j hj⟩)
  obtain ⟨computed, copied, cPC, copy⟩ := tail_copy_loaded base a aLive aPc aCode aIndex
    ⟨entry.copyExit, entry.copyBack⟩ r aRem small tailSep tailSrc
  have complete := copyRun.toLoaded.append gateRun.toLoaded
  obtain rfl := complete.unique copied
  have cStack : c.regs.get .rsp = stackBuffer s := (copy.regs _ (by decide) (by decide)).trans aStack
  have cRem : (c.regs.get .r9).toNat = r := by rw [copy.regs _ (by decide) (by decide), aRem]
  have cOutside (p : Val) (outside : 128 ≤ (p - stackBuffer s).toNat) :
      c.mem.read p = s.mem.read p := by
    rw [copy.frame p (by unfold padBase; rw [aStack]; omega), aMem]
    exact zOutside p outside
  have cCode : ImageLoaded base c := fun j hj => (cOutside _ (entry.codeFrame j hj)).trans (entry.code j hj)
  refine ((header_data_footprint headRun).weaken (fun _ h => .inl h) (fun _ h => h.elim)).append
    (((zero_padding_data_footprint zeroRun hAligned).weaken (fun _ h => h.elim) ?_).append
      ((lenRun.noData_bounded prepare_length_no_data).append
        (((copy_prefix_footprint copyRun aLive aPc aCode aIndex ⟨entry.copyExit, entry.copyBack⟩
          r aRem small tailSep tailSrc (Nat.le_refl r)).weaken ?_ ?_).append
          ((gateRun.noData_bounded copy_test_no_data).append
            ((suffix_data_footprint suffixRun cPC cCode cRem small entry.shortPadding
              (fun j hj => by rw [cStack]; exact entry.codeFrame j hj)).weaken (fun _ h => h.elim) ?_)))))
  · intro p hit
    simpa only [hStack] using hit
  · intro p hit
    obtain ⟨j,hj,eq⟩ := hit
    exact .inr ⟨_, validTail j hj, eq.trans (tailAddress j)⟩
  · intro p hit
    obtain ⟨j,hj,eq⟩ := hit
    exact ⟨j,by omega, by simpa only [aStack] using eq⟩
  · intro p hit
    simpa only [cStack] using hit


def nativeCallCode (data : ByteArray) : List Instr :=
  paddingCode data ++ readInitialState ++ preparedCallCode data

structure NativeResult (s out : Cpu) (data : ByteArray) : Prop where
  live : out.stopped = false
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8
  status : out.regs.get .rax = 0
  saved : ∀ reg, ShouldPreserve reg → out.regs.get reg = s.regs.get reg
  frame : ∀ p, 128 ≤ (p - stackBuffer s).toNat →
    (∀ j, j < 32 → p ≠ s.regs.get .rsi + BitVec.ofNat 64 j) → out.mem.read p = s.mem.read p
  digest : outputBytes out.mem (s.regs.get .rsi) = EthLib.Base.packBytes (hash32 data)

set_option maxRecDepth 10000 in
/-- The x86-64 SHA-NI routine executes from the raw ByteList entry through RET
and writes the pinned EthLib digest. Stack and output are the only writable
regions in the conclusion, with arbitrary original bytes elsewhere. -/
theorem native_call (base : Val) (s : Cpu) (data : ByteArray) (entry : NativeEntry base s data) :
    ∃ out, LoadedSteps base (nativeCallCode data) s out ∧ NativeResult s out data := by
  obtain ⟨pad, paddingRun, ready⟩ := padding_loaded base s data entry
  obtain ⟨init, initRun, initPc, initLive, initMem, initRegs, init1, init2, initMask⟩ :=
    init_loaded base pad ready.code ready.live ready.pc entry.baseAligned ready.indexAligned
  have stack : init.regs.get .rsp = stackBuffer s := by simp [initRegs, ready.stack, Regs.get_set_ne]
  have dst : init.regs.get .rsi = s.regs.get .rsi := by simp [initRegs, ready.dst, Regs.get_set_ne]
  have payload : init.regs.get .rdx = payloadAddress s := by simp [initRegs, ready.payload, Regs.get_set_ne]
  have count : init.regs.get .r8 = BitVec.ofNat 64 (data.size / 64) := by
    simp [initRegs, ready.count, Regs.get_set_ne]
  have phase : init.regs.get .r11 = BitVec.ofNat 64 (paddingBlockCount data) := by
    simp [initRegs, ready.phase, Regs.get_set_ne]
  have pool : init.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128) := by simp [initRegs]
  have initCode : ImageLoaded base init := by intro j hj; rw [initMem]; exact ready.code j hj
  have initInput (i : Fin data.size) :
      init.mem.read (init.regs.get .rdx + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec := by
    rw [initMem, payload, ready.frame _ (entry.payloadFrame i), entry.input]
  have initPad (i : Fin (64 * paddingBlockCount data)) :
      init.mem.read (init.regs.get .rsp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec := by
    rw [initMem, stack, ← ready.stack]
    exact ready.bytes i
  have stackSlot : init.regs.get .rsp + 0x88 = s.regs.get .rsp := by
    rw [stack, stackBuffer, BitVec.sub_add_cancel]
  have slotMem : init.mem.readSize .q (init.regs.get .rsp + 0x88) =
      s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stackSlot, initMem]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    apply ready.frame
    have eq : s.regs.get .rsp + BitVec.ofNat 64 j =
        stackBuffer s + BitVec.ofNat 64 (136 + j) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← stack]
      exact congrArg (fun address : Val => address + BitVec.ofNat 64 j) stackSlot.symm
    rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨out, body, result⟩ := prepared_call base init data entry.limit initInput initPad
    initCode initLive initPc entry.blockExit entry.blockBack entry.serialize entry.baseAligned
    count phase pool initMask init1 init2
    (by rw [dst]; exact entry.codeOutput) (by rw [stackSlot, dst]; exact entry.returnOutput)
    (by rw [slotMem]; exact entry.returnCanonical)
  refine ⟨out, by simpa only [nativeCallCode, List.append_assoc] using paddingRun.append (initRun.append body),
    ⟨result.live, result.pc.trans slotMem, ?_, result.status, ?_, ?_, ?_⟩⟩
  · rw [result.stack, show init.regs.get .rsp + (0x90 : Val) = init.regs.get .rsp + 0x88 + 8 from by
      rw [BitVec.add_assoc]; rfl, stackSlot]
  · intro reg saved
    rcases saved with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [result.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)] <;>
      simp [initRegs, Regs.get_set_ne] <;>
      apply ready.saved <;> simp [ShouldPreserve]
  · intro p outside noOutput
    rw [result.frame p (by rw [dst]; exact noOutput), initMem, ready.frame p outside]
  · rw [← dst]
    exact result.digest


structure PublicInputs (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  source : s.regs.get .rdi = t.regs.get .rdi
  digest : s.regs.get .rsi = t.regs.get .rsi
  offset : s.mem.readSize .q (s.regs.get .rdi + 8) = t.mem.readSize .q (t.regs.get .rdi + 8)
  returns : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem PublicInputs.payload {s t : Cpu} (sameInputs : PublicInputs s t) : payloadAddress s = payloadAddress t := by
  unfold payloadAddress
  rw [sameInputs.offset,sameInputs.source]

private theorem padding_public {base s h z a w c out data x1 x2 x3 x4 x5 x6}
    (entry : NativeEntry base s data)
    (headRun : ObservedSteps base entryInstructions s h x1)
    (zeroRun : ObservedSteps base zeroPaddingInstructions h z x2)
    (lenRun : ObservedSteps base (lengthInstrs prepareLength) z a x3)
    (copyRun : ObservedSteps base (copyPrefixCode (data.size % 64)) a w x4)
    (gateRun : ObservedSteps base copyTestCode w c x5)
    (suffixRun : ObservedSteps base (suffixCode (data.size % 64)) c out x6) :
    h.rip = base + 0x13 ∧ z.rip = base + 0x46 ∧ w.rip = base + 0x60 ∧ c.rip = base + 0x73 ∧
    h.regs.get .rsp = stackBuffer s ∧ z.regs.get .rsp = stackBuffer s ∧
    a.regs.get .rsp = stackBuffer s ∧ w.regs.get .rsp = stackBuffer s ∧ c.regs.get .rsp = stackBuffer s ∧
    TailEntry base a (data.size % 64) ∧
    a.regs.get .r10 = payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64) ∧
    (c.regs.get .r9).toNat = data.size % 64 ∧ ImageLoaded base c := by
  let r := data.size % 64
  have small : r < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨computed, head, hLive, hPc, hMem, _, hRegs⟩ :=
    header_loaded base s entry.code entry.live entry.pc
  obtain rfl := headRun.toLoaded.unique head
  have hCode : ImageLoaded base h := fun j hj => by rw [hMem]; exact entry.code j hj
  have hStack : h.regs.get .rsp = stackBuffer s := by simp [hRegs, stackBuffer, Regs.get_set_ne]
  have hAligned : (h.regs.get .rsp).toNat % 16 = 0 := by rw [hStack]; exact entry.stackAligned
  obtain ⟨computed, zero, zLive, zPc, zRegs, _, zFrame⟩ :=
    zero_padding_loaded base h hCode hLive hPc hAligned
      (fun k hk j hj => by rw [hStack]; exact distinctFromFrame _ _ j hj (entry.codeFrame k hk))
  obtain rfl := zeroRun.toLoaded.unique zero
  have zStack : z.regs.get .rsp = stackBuffer s := by rw [zRegs, hStack]
  have zOutside (p : Val) (outside : 128 ≤ (p - stackBuffer s).toNat) :
      z.mem.read p = s.mem.read p := by
    rw [zFrame p (fun j hj => by rw [hStack]; exact distinctFromFrame p _ j hj outside), hMem]
  have zCode : ImageLoaded base z := fun j hj => (zOutside _ (entry.codeFrame j hj)).trans (entry.code j hj)
  obtain ⟨computed, len, aLive, aPc, aMem, aRegs⟩ := padding_length_loaded base z zCode zLive zPc
  obtain rfl := lenRun.toLoaded.unique len
  have aStack : a.regs.get .rsp = stackBuffer s := by simp [aRegs, Regs.get_set_ne, zStack]
  have size : (z.regs.get .rcx).toNat = data.size := by
    rw [zRegs, hRegs]
    simpa [Regs.get_set_ne] using entry.size
  have aRem : (a.regs.get .r9).toNat = r := by
    simp [aRegs, Regs.get_set_ne, size, r]
    omega
  have aTail : a.regs.get .r10 = payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64) := by
    simp [aRegs, zRegs, hRegs, payloadAddress, Regs.get_set_ne, size]
    exact congrArg (fun n : Nat => BitVec.ofNat 64 (n / 64 * 64)) entry.size
  have aCode : ImageLoaded base a := fun j hj => by rw [aMem]; exact zCode j hj
  have aIndex : a.regs.get .rax = 0 := by simp [aRegs]
  have validTail (j : Nat) (hj : j < r) : data.size / 64 * 64 + j < data.size := by dsimp [r] at hj; omega
  have tailAddress (j : Nat) :
      a.regs.get .r10 + BitVec.ofNat 64 j =
        payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64 + j) := by
    rw [aTail, BitVec.add_assoc, ← BitVec.ofNat_add]
  have tailSep (j : Nat) (hj : j < image.size) :
      64 ≤ (base + BitVec.ofNat 64 j - padBase a).toNat := by
    unfold padBase
    rw [aStack]
    exact Nat.le_trans (by decide) (entry.codeFrame j hj)
  have tailSrc (j : Nat) (hj : j < r) :
      64 ≤ (a.regs.get .r10 + BitVec.ofNat 64 j - padBase a).toNat := by
    unfold padBase
    rw [aStack, tailAddress]
    exact Nat.le_trans (by decide) (entry.payloadFrame ⟨_, validTail j hj⟩)
  obtain ⟨computed, copied, cPC, copy⟩ := tail_copy_loaded base a aLive aPc aCode aIndex
    ⟨entry.copyExit, entry.copyBack⟩ r aRem small tailSep tailSrc
  have complete := copyRun.toLoaded.append gateRun.toLoaded
  obtain rfl := complete.unique copied
  have cStack : c.regs.get .rsp = stackBuffer s := (copy.regs .rsp (by decide) (by decide)).trans aStack
  have cRem : (c.regs.get .r9).toNat = r := by rw [copy.regs .r9 (by decide) (by decide), aRem]
  have cOutside (p : Val) (outside : 128 ≤ (p - stackBuffer s).toNat) :
      c.mem.read p = s.mem.read p := by
    rw [copy.frame p (by unfold padBase; rw [aStack]; omega), aMem]
    exact zOutside p outside
  have cCode : ImageLoaded base c := fun j hj => (cOutside _ (entry.codeFrame j hj)).trans (entry.code j hj)

  obtain ⟨computed,prefixSteps,prefixPC,prefixResult⟩ :=
    copy_prefix base a aLive aPc aCode aIndex ⟨entry.copyExit,entry.copyBack⟩ r aRem small tailSep tailSrc r (Nat.le_refl r)
  obtain rfl := copyRun.toLoaded.unique prefixSteps
  exact ⟨hPc,zPc,prefixPC,cPC,hStack,zStack,aStack,
    (prefixResult.regs .rsp (by decide) (by decide)).trans aStack,cStack,
    ⟨aLive,aPc,aCode,aIndex,aRem,tailSep,tailSrc⟩,aTail,cRem,cCode⟩

theorem padding_trace_eq {base s t out other data data' left right}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (sameInputs : PublicInputs s t) (size : data.size = data'.size)
    (l : ObservedSteps base (paddingCode data) s out left)
    (q : ObservedSteps base (paddingCode data') t other right) :
    left = right := by
  simp only [paddingCode,List.append_assoc] at l q
  obtain ⟨h,x1,more,rfl,lh,lrest⟩ := l.splitAt
  obtain ⟨z,x2,more,rfl,lz,lrest⟩ := lrest.splitAt
  obtain ⟨a,x3,more,rfl,la,lrest⟩ := lrest.splitAt
  obtain ⟨w,x4,more,rfl,lw,lrest⟩ := lrest.splitAt
  obtain ⟨c,x5,x6,rfl,lc,ls⟩ := lrest.splitAt
  obtain ⟨h',y1,more,rfl,rh,rrest⟩ := q.splitAt
  obtain ⟨z',y2,more,rfl,rz,rrest⟩ := rrest.splitAt
  obtain ⟨a',y3,more,rfl,ra,rrest⟩ := rrest.splitAt
  obtain ⟨w',y4,more,rfl,rw_,rrest⟩ := rrest.splitAt
  obtain ⟨c',y5,y6,rfl,rc,rs⟩ := rrest.splitAt
  obtain ⟨hPC,zPC,wPC,cPC,hSP,zSP,aSP,wSP,cSP,tail,tailSrc,rem,code⟩ :=
    padding_public entry lh lz la lw lc ls
  obtain ⟨hPC',zPC',wPC',cPC',hSP',zSP',aSP',wSP',cSP',tail',tailSrc',rem',code'⟩ :=
    padding_public entry' rh rz ra rw_ rc rs
  have stack : stackBuffer s = stackBuffer t := by simp [stackBuffer,sameInputs.stack]
  rw [← size] at rw_ rs tail' rem'
  rw [header_trace_eq lh rh (entry.pc.trans entry'.pc.symm) sameInputs.stack sameInputs.source,
    zero_padding_trace_eq lz rz (by rw [hSP]; exact entry.stackAligned) (hPC.trans hPC'.symm)
      (by rw [hSP,hSP',stack]),
    prepare_length_trace_eq la ra (zPC.trans zPC'.symm) (by rw [zSP,zSP',stack]),
    copy_prefix_trace_eq lw rw_ tail tail' ⟨entry.copyExit,entry.copyBack⟩ (Nat.mod_lt _ (by decide))
      (Nat.le_refl _) (by rw [aSP,aSP',stack]) (by rw [tailSrc,tailSrc',sameInputs.payload,size]),
    copy_test_trace_eq lc rc (wPC.trans wPC'.symm) (by rw [wSP,wSP',stack])
      (cPC.trans cPC'.symm) (by rw [cSP,cSP',stack]),
    suffix_trace_eq ls rs cPC cPC' code code' rem rem' (Nat.mod_lt _ (by decide)) entry.shortPadding
      (fun j hj => by rw [cSP]; exact entry.codeFrame j hj) (by rw [cSP,cSP',stack])]

end Crypto.X86_64.SHA
