import Proofs.ARM64.SHAPaddingSuffix
import Models.ARM64CallFrame

namespace Crypto.ARM64.SHA

open EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout (implPaddedBytes)
open Crypto.ARM64.Imported (memoryBytes32 nonvolatile paddingBlockCount paddingBlockCount_bytes
  lengthOffset lengthOffset_bounds suffixMemory_byte suffixMemory_outside paddingByte_matches_reference
  paddingByte ofNat_full_blocks ofNat_tail_offset)

structure NativeEntry (base : BitVec 64) (s : Arm64.State) (data : ByteArray) : Prop where
  code : (program base).CodeLoaded s.mem
  live : s.status = .Running
  pc : s.pc = base
  bound : data.size < 2^61
  offsetRead : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true
  lengthRead : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true
  size : s.mem.read64 (s.readReg64 .x0 + 16) = BitVec.ofNat 64 data.size
  stackAligned : (stackBuffer s).toNat % 16 = 0
  codeFrame : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - stackBuffer s).toNat
  inputFrame : ∀ i : Fin data.size, 128 ≤ (payloadAddress s + BitVec.ofNat 64 i.val - stackBuffer s).toNat
  input : ∀ i : Fin data.size, s.mem.read8 (payloadAddress s + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec
  tailReads : ∀ i : Fin data.size, s.mem.canRead (payloadAddress s + BitVec.ofNat 64 i.val) 1 = true
  fullReads : ∀ j, j < data.size / 64 → s.mem.canRead (payloadAddress s + BitVec.ofNat 64 (64*j)) 64 = true
  stackWrites : ∀ j n, j + n ≤ 128 → s.mem.canWrite (stackBuffer s + BitVec.ofNat 64 j) n = true
  stackReads : ∀ j, j < paddingBlockCount data → s.mem.canRead (stackBuffer s + BitVec.ofNat 64 (64*j)) 64 = true
  output : s.mem.canWrite (s.readReg64 .x1) 32 = true
  codeOutput : ∀ j, j < (program base).code.length → 32 ≤ (base + BitVec.ofNat 64 j - s.readReg64 .x1).toNat

structure PaddingReady (base : BitVec 64) (s out : Arm64.State) (data : ByteArray) : Prop where
  code : (program base).CodeLoaded out.mem
  pc : out.pc = base + 0x84
  live : out.status = .Running
  stack : out.sp = stackBuffer s
  dst : out.readReg64 .x1 = s.readReg64 .x1
  payload : out.readReg64 .x2 = payloadAddress s
  count : out.readReg64 .x3 = BitVec.ofNat 64 (data.size / 64)
  padding : out.readReg64 .x6 = BitVec.ofNat 64 (paddingBlockCount data)
  frame : ∀ p, 128 ≤ (p - stackBuffer s).toNat → out.mem.cells p = s.mem.cells p
  bytes : ∀ i : Fin (64 * paddingBlockCount data), out.mem.read8 (out.sp + BitVec.ofNat 64 i.val) =
    ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec
  readable : ∀ p w, s.mem.canRead p w = true → out.mem.canRead p w = true
  writable : ∀ p w, out.mem.canWrite p w = s.mem.canWrite p w
  fpsr : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  saved : nonvolatile out = nonvolatile s

private theorem stack_aligned (s : Arm64.State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  unfold Arm64.State.spAligned
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change s.sp.toNat &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

private theorem frame_keeps_code (base : BitVec 64) (s out : Arm64.State) (code : (program base).CodeLoaded s.mem)
    (frame : ∀ j, j < (program base).code.length →
      out.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j)) :
    (program base).CodeLoaded out.mem := by
  obtain ⟨ba, bl, bc⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
  apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
  refine ⟨ba,bl,?_⟩
  intro j hj
  have cell : out.mem.cells ((program base).base + BitVec.ofNat 64 j) =
      s.mem.cells ((program base).base + BitVec.ofNat 64 j) := frame j hj
  simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using bc j hj

private theorem x16_view (s : Arm64.State) : (suffixView s).readReg64 .x16 = s.sp := rfl

private theorem read_frame (m m' : Arm64.Memory) (p : BitVec 64) (eq : m.cells p = m'.cells p) :
    m.read8 p = m'.read8 p := by simp only [Arm64.Memory.read8, eq]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1100000 in
theorem padding_loaded (base : BitVec 64) (s : Arm64.State) (data : ByteArray) (entry : NativeEntry base s data) :
    ∃ out, ObservedExecution base s out ∧ PaddingReady base s out data := by
  let r := data.size % 64
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have big : data.size < 2^64 := by have := entry.bound; omega
  obtain ⟨h, hRun, header⟩ := header_loaded base s entry.code entry.live entry.pc entry.offsetRead entry.lengthRead
  have hCode : (program base).CodeLoaded h.mem := by rw [header.mem]; exact entry.code
  have hAlign : h.spAligned = true := stack_aligned h (by rw [header.stack]; exact entry.stackAligned)
  obtain ⟨z, zRun, zPc, zLive, zSp, zRegs, zFp, zVec, zTLS, zBytes, zFrame, zWrite, zRead⟩ :=
    zero_padding_loaded base h hCode (header.live.trans entry.live) header.pc hAlign
      (fun i => by rw [header.mem, header.stack]; exact entry.stackWrites (8*i.val) 8 (by have := i.isLt; omega))
      (fun j hj => by rw [header.stack]; exact entry.codeFrame j hj)
  have frameZ (p : BitVec 64) (sep : 128 ≤ (p - stackBuffer s).toNat) :
      z.mem.cells p = s.mem.cells p := by
    rw [zFrame p (by rw [header.stack]; exact sep), header.mem]
  have zCode := frame_keeps_code base s z entry.code (fun j hj => frameZ _ (entry.codeFrame j hj))
  obtain ⟨a, aRun, setup⟩ := setup_loaded base z zCode (zLive.trans (header.live.trans entry.live)) zPc
  have aCode : (program base).CodeLoaded a.mem := by rw [setup.mem]; exact zCode
  have aStack := setup.stack.trans (zSp.trans header.stack)
  have aLive := setup.live.trans (zLive.trans (header.live.trans entry.live))
  have zReadsReg (g : Arm64.Reg) : z.readReg64 g = h.readReg64 g := by
    cases g with
    | sp => exact zSp
    | xzr => rfl
    | gpr k => simp only [Arm64.State.readReg64, zRegs]
  have aPayload := setup.payload.trans ((zReadsReg .x2).trans header.payload)
  have zCount : z.readReg64 .x15 = BitVec.ofNat 64 data.size :=
    (zReadsReg .x15).trans (header.count.trans entry.size)
  have aCount := setup.count.trans zCount
  have aRem : (a.readReg64 .x17).toNat = r := by
    rw [setup.rem, zCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt big]
  have aTail : a.readReg64 .x5 = payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64) := by
    rw [setup.tail, zCount, ofNat_tail_offset _ big, zReadsReg .x2, header.payload]
  have aBlock : a.readReg64 .x3 = BitVec.ofNat 64 (data.size / 64) := by
    rw [setup.blocks, zCount, ofNat_full_blocks _ big]
  have tailBound (i : Nat) (hi : i < r) : data.size / 64 * 64 + i < data.size := by dsimp [r] at hi; omega
  have tailAddr (i : Nat) : a.readReg64 .x5 + BitVec.ofNat 64 i =
      payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64 + i) := by
    rw [aTail, BitVec.add_assoc, ← BitVec.ofNat_add]
  have aWrite (p : BitVec 64) (w : Nat) : a.mem.canWrite p w = s.mem.canWrite p w := by
    rw [setup.mem, zWrite, header.mem]
  have aRead (p : BitVec 64) (w : Nat) (before : s.mem.canRead p w = true) :
      a.mem.canRead p w = true := by
    rw [setup.mem]; apply zRead; rwa [header.mem]
  obtain ⟨c, cRun, cPc, copied⟩ := tail_copy_loaded base a r hr aCode aLive setup.pc aRem setup.index
    (stack_aligned a (by rw [aStack]; exact entry.stackAligned))
    (fun i hi => by rw [tailAddr]; exact aRead _ _ (entry.tailReads ⟨_,tailBound i hi⟩))
    (fun i hi => by rw [tailAddr,aStack]; exact entry.inputFrame ⟨_,tailBound i hi⟩)
    (fun i hi => by rw [aStack,aWrite]; exact entry.stackWrites i 1 (by omega))
    (fun j hj => by rw [aStack]; exact entry.codeFrame j hj)
  have cStack := copied.sp.trans aStack
  have cFrame (p : BitVec 64) (sep : 128 ≤ (p - stackBuffer s).toNat) :
      c.mem.cells p = s.mem.cells p := by
    rw [copied.frame p (by rw [aStack]; omega), setup.mem, frameZ p sep]
  have cCode := frame_keeps_code base s c entry.code (fun j hj => cFrame _ (entry.codeFrame j hj))
  have cRem : (c.readReg64 .x17).toNat = r := by rw [copied.gpr _ (by decide) (by decide), aRem]
  have cCount := (copied.gpr .x15 (by decide) (by decide)).trans aCount
  have cPayload := (copied.gpr .x2 (by decide) (by decide)).trans aPayload
  have cBlock := (copied.gpr .x3 (by decide) (by decide)).trans aBlock
  have cDst := (copied.gpr .x1 (by decide) (by decide)).trans
    (setup.dst.trans ((zReadsReg .x1).trans header.dst))
  have cWrite (p : BitVec 64) (w : Nat) : c.mem.canWrite p w = s.mem.canWrite p w :=
    (copied.writable p w).trans (aWrite p w)
  have cRead (p : BitVec 64) (w : Nat) (before : s.mem.canRead p w = true) :
      c.mem.canRead p w = true := copied.readable p w (aRead p w before)
  have tailBytes (i : Fin 128) : c.mem.read8 (c.sp + BitVec.ofNat 64 i.val) =
      if i.val < r then (data.get! (data.size / 64 * 64 + i.val)).toBitVec else 0 := by
    rw [copied.sp]
    by_cases hi : i.val < r
    · rw [if_pos hi, copied.bytes _ hi, tailAddr, setup.mem]
      exact (read_frame _ _ _ (frameZ _ (entry.inputFrame ⟨_,tailBound _ hi⟩))).trans
        (entry.input ⟨_,tailBound _ hi⟩)
    · rw [if_neg hi]
      have unchanged : r ≤ (a.sp + BitVec.ofNat 64 i.val - a.sp).toNat := by
        rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
        omega
      rw [read_frame _ _ _ (copied.frame _ unchanged), setup.mem, setup.stack, zSp]
      exact zBytes i
  obtain ⟨out, sRun, suffix⟩ := suffix_loaded base c r cCode (copied.live.trans aLive) cPc cRem hr
    (stack_aligned c (by rw [cStack]; exact entry.stackAligned))
    (by rw [cWrite,cStack]; exact entry.stackWrites r 1 (by omega))
    (by rw [cWrite,cStack]; exact entry.stackWrites _ 8 (lengthOffset_bounds r hr).2)
    (fun j hj => by rw [cStack]; exact entry.codeFrame j hj)
  have frame (p : BitVec 64) (sep : 128 ≤ (p - stackBuffer s).toNat) :
      out.mem.cells p = s.mem.cells p := by
    rw [suffix.mem, suffixMemory_outside _ _ hr p (by rw [x16_view,cStack]; exact sep)]
    exact cFrame p sep
  refine ⟨out, chain hRun (chain zRun (chain aRun (chain cRun sRun))),
    ⟨frame_keeps_code base s out entry.code (fun j hj => frame _ (entry.codeFrame j hj)),
      suffix.pc, suffix.live.trans (copied.live.trans aLive), suffix.stack.trans cStack,
      suffix.dst.trans cDst, suffix.payload.trans cPayload, suffix.blocks.trans cBlock, ?_, frame,
      ?_, ?_, ?_, suffix.fpsr.trans (copied.fpsr.trans (setup.fpStatus.trans (zFp.trans header.fpStatus))),
      suffix.vectors.trans (copied.vectors.trans (setup.vectors.trans (zVec.trans header.vectors))),
      suffix.threadPointer.trans (copied.threadPointer.trans
        (setup.threadPointer.trans (zTLS.trans header.threadPointer))), ?_⟩⟩
  · rw [suffix.phase]
    unfold paddingBlockCount
    split <;> rfl
  · intro i
    have bound : i.val < lengthOffset r + 8 := by rw [← paddingBlockCount_bytes]; exact i.isLt
    have valid : i.val < 128 := Nat.lt_of_lt_of_le bound (lengthOffset_bounds r hr).2
    rw [suffix.stack, suffix.mem, ← x16_view c]
    rw [suffixMemory_byte _ r hr ⟨i.val,valid⟩]
    have hview : ((suffixView c).readReg64 .x15).toNat = data.size := by
      change (c.readReg64 .x15).toNat = _
      rw [cCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt big]
    have htail (k : Fin (data.size % 64)) :
        (suffixView c).mem.read8 (Crypto.ARM64.Imported.tailPointer (suffixView c) + BitVec.ofNat 64 k.val) =
          (data.get! (data.size / 64 * 64 + k.val)).toBitVec := by
      have address : Crypto.ARM64.Imported.tailPointer (suffixView c) + BitVec.ofNat 64 k.val =
          payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64 + k.val) := by
        unfold Crypto.ARM64.Imported.tailPointer
        change c.readReg64 .x2 + (((c.readReg64 .x15) >>> 6) <<< 6) + _ = _
        rw [cCount,cPayload,ofNat_tail_offset _ big,BitVec.add_assoc,← BitVec.ofNat_add]
      rw [address]
      exact (read_frame _ _ _ (cFrame _ (entry.inputFrame ⟨_,tailBound _ k.isLt⟩))).trans
        (entry.input ⟨_,tailBound _ k.isLt⟩)
    have pure := paddingByte_matches_reference (suffixView c) data hview htail i.val bound
    rw [Nat.mul_comm 64 (data.size / 64), ← pure]
    unfold paddingByte
    rw [hview]
    rw [show (suffixView c).mem.read8 ((suffixView c).readReg64 .x16 + BitVec.ofNat 64 i.val) =
        _ from tailBytes ⟨i.val,valid⟩]
    by_cases first : i.val < r
    · have ho := (lengthOffset_bounds r hr).1
      rw [if_neg (show ¬ (lengthOffset r ≤ i.val ∧ i.val < lengthOffset r + 8) by omega),
        if_neg (show i.val ≠ r by omega), if_pos first, if_pos first]
      exact (htail ⟨i.val,first⟩).symm
    · rw [if_neg first, if_neg first]
      by_cases mark : i.val = r
      · have ho := (lengthOffset_bounds r hr).1
        rw [if_neg (show ¬ (lengthOffset r ≤ i.val ∧ i.val < lengthOffset r + 8) by omega),
          if_pos mark, if_pos mark]
      · rw [if_neg mark, if_neg mark]
        rfl
  · intro p w old
    rw [suffix.mem]
    exact suffix_readable c r p w (cRead p w old)
  · intro p w
    rw [suffix.mem,suffix_writable,cWrite]
  · rw [suffix.saved]
    have cSaved : nonvolatile c = nonvolatile a := by
      funext i
      let g := Arm64.Reg.gpr (BitVec.ofNat 5 (18+i.val))
      have gi := i.isLt
      have neq (j : BitVec 5) (hj : j.toNat < 18) : g ≠ Arm64.Reg.gpr j := by
        intro e
        have h := congrArg BitVec.toNat (Arm64.Reg.gpr.inj e)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
        omega
      exact copied.gpr g (neq 6 (by decide)) (neq 7 (by decide))
    have zSaved : nonvolatile z = nonvolatile h := funext fun i => zReadsReg _
    exact cSaved.trans (setup.saved.trans (zSaved.trans header.saved))

structure PublicInputs (s t : Arm64.State) : Prop where
  stack : s.sp = t.sp
  source : s.readReg64 .x0 = t.readReg64 .x0
  destination : s.readReg64 .x1 = t.readReg64 .x1
  offset : s.mem.read64 (s.readReg64 .x0 + 8) = t.mem.read64 (t.readReg64 .x0 + 8)
  returns : s.readReg64 .x30 = t.readReg64 .x30

theorem PublicInputs.payload {s t} (same : PublicInputs s t) : payloadAddress s = payloadAddress t := by
  unfold payloadAddress
  rw [same.offset,same.source]

private theorem header_code {base s h} {data : ByteArray} (entry : NativeEntry base s data)
    (header : HeaderReady base s h) : (program base).CodeLoaded h.mem := by
  rw [header.mem]
  exact entry.code

private theorem zeroed_code {base s h z} {data : ByteArray} (entry : NativeEntry base s data)
    (header : HeaderReady base s h) (zero : ZeroReady base h z) : (program base).CodeLoaded z.mem :=
  frame_keeps_code base h z (header_code entry header)
    (fun j hj => zero.frame _ (by rw [header.stack]; exact entry.codeFrame j hj))

private structure TailReady (base : BitVec 64) (s a : Arm64.State) (data : ByteArray) : Prop where
  entry : TailEntry base a (data.size % 64)
  stack : a.sp = stackBuffer s
  tailPointer : a.readReg64 .x5 = payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64)
  payload : a.readReg64 .x2 = payloadAddress s
  count : a.readReg64 .x3 = BitVec.ofNat 64 (data.size / 64)
  dst : a.readReg64 .x1 = s.readReg64 .x1
  link : a.readReg64 .x30 = s.readReg64 .x30
  frame : ∀ p, 128 ≤ (p - stackBuffer s).toNat → a.mem.cells p = s.mem.cells p
  reads : ∀ p n, s.mem.canRead p n = true → a.mem.canRead p n = true
  writes : ∀ p n, a.mem.canWrite p n = s.mem.canWrite p n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1300000 in
private theorem tail_ready {base s h z a data}
    (entry : NativeEntry base s data) (header : HeaderReady base s h)
    (zero : ZeroReady base h z) (setup : SetupReady base z a) :
    TailReady base s a data := by
  let r := data.size % 64
  have big : data.size < 2^64 := by have := entry.bound; omega
  have frameZ (p : BitVec 64) (sep : 128 ≤ (p - stackBuffer s).toNat) :
      z.mem.cells p = s.mem.cells p := by
    rw [zero.frame p (by rw [header.stack]; exact sep), header.mem]
  have zCode := zeroed_code entry header zero
  have aCode : (program base).CodeLoaded a.mem := by rw [setup.mem]; exact zCode
  have aStack := setup.stack.trans (zero.stack.trans header.stack)
  have aLive := setup.live.trans (zero.live.trans (header.live.trans entry.live))
  have zReadsReg (g : Arm64.Reg) : z.readReg64 g = h.readReg64 g := by
    cases g with
    | sp => exact zero.stack
    | xzr => rfl
    | gpr k => simp only [Arm64.State.readReg64, zero.regs]
  have aPayload := setup.payload.trans ((zReadsReg .x2).trans header.payload)
  have zCount : z.readReg64 .x15 = BitVec.ofNat 64 data.size :=
    (zReadsReg .x15).trans (header.count.trans entry.size)
  have aRem : (a.readReg64 .x17).toNat = r := by
    rw [setup.rem, zCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt big]
  have aTail : a.readReg64 .x5 = payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64) := by
    rw [setup.tail, zCount, ofNat_tail_offset _ big, zReadsReg .x2, header.payload]
  have aBlock : a.readReg64 .x3 = BitVec.ofNat 64 (data.size / 64) := by
    rw [setup.blocks, zCount, ofNat_full_blocks _ big]
  have tailBound (i : Nat) (hi : i < r) : data.size / 64 * 64 + i < data.size := by dsimp [r] at hi; omega
  have tailAddr (i : Nat) : a.readReg64 .x5 + BitVec.ofNat 64 i =
      payloadAddress s + BitVec.ofNat 64 (data.size / 64 * 64 + i) := by
    rw [aTail, BitVec.add_assoc, ← BitVec.ofNat_add]
  have aWrite (p : BitVec 64) (w : Nat) : a.mem.canWrite p w = s.mem.canWrite p w := by
    rw [setup.mem, zero.writable, header.mem]
  have aRead (p : BitVec 64) (w : Nat) (before : s.mem.canRead p w = true) :
      a.mem.canRead p w = true := by
    rw [setup.mem]; apply zero.readable; rwa [header.mem]

  have dst := setup.dst.trans ((zReadsReg .x1).trans header.dst)
  have headerLink : h.readReg64 .x30 = s.readReg64 .x30 := congrFun header.saved ⟨12,by decide⟩
  have setupLink : a.readReg64 .x30 = z.readReg64 .x30 := congrFun setup.saved ⟨12,by decide⟩
  have link := setupLink.trans ((zReadsReg .x30).trans headerLink)
  refine ⟨⟨aCode,aLive,setup.pc,aRem,setup.index,stack_aligned a (by rw [aStack]; exact entry.stackAligned),
    ?_,?_,?_,?_⟩,aStack,aTail,aPayload,aBlock,dst,link,?_,aRead,aWrite⟩
  · intro i hi
    rw [tailAddr]
    exact aRead _ _ (entry.tailReads ⟨_,tailBound i hi⟩)
  · intro i hi
    rw [tailAddr,aStack]
    exact entry.inputFrame ⟨_,tailBound i hi⟩
  · intro i hi
    rw [aStack,aWrite]
    exact entry.stackWrites i 1 (by omega)
  · intro j hj
    rw [aStack]
    exact entry.codeFrame j hj
  · intro p sep
    rw [setup.mem,frameZ p sep]

private structure PaddingForTrace (base : BitVec 64) (s pad : Arm64.State) (data : ByteArray) : Prop where
  code : (program base).CodeLoaded pad.mem
  pc : pad.pc = base + 0x84
  live : pad.status = .Running
  stack : pad.sp = stackBuffer s
  dst : pad.readReg64 .x1 = s.readReg64 .x1
  link : pad.readReg64 .x30 = s.readReg64 .x30
  payload : pad.readReg64 .x2 = payloadAddress s
  count : pad.readReg64 .x3 = BitVec.ofNat 64 (data.size / 64)
  phase : pad.readReg64 .x6 = BitVec.ofNat 64 (paddingBlockCount data)
  reads : ∀ p n, s.mem.canRead p n = true → pad.mem.canRead p n = true
  writes : ∀ p n, pad.mem.canWrite p n = s.mem.canWrite p n

private theorem copy_code {base s a c data} (entry : NativeEntry base s data)
    (ready : TailReady base s a data) (copied : TailCopied a c (data.size % 64)) :
    (program base).CodeLoaded c.mem := by
  apply frame_keeps_code base s c entry.code
  intro j hj
  have sep := entry.codeFrame j hj
  rw [copied.frame _ (by rw [ready.stack]; have := Nat.mod_lt data.size (show 0 < 64 by decide); omega),
    ready.frame _ sep]

private theorem finish_suffix {base s a c out data} (entry : NativeEntry base s data)
    (ready : TailReady base s a data) (copied : TailCopied a c (data.size % 64))
    (suffix : SuffixReady base c out (data.size % 64)) :
    PaddingForTrace base s out data := by
  have stack := copied.sp.trans ready.stack
  have small := Nat.mod_lt data.size (show 0 < 64 by decide)
  have code : (program base).CodeLoaded out.mem := by
    apply frame_keeps_code base c out (copy_code entry ready copied)
    intro j hj
    rw [suffix.mem]
    exact suffixMemory_outside _ _ small _ (by rw [x16_view,stack]; exact entry.codeFrame j hj)
  refine ⟨code,suffix.pc,suffix.live.trans (copied.live.trans ready.entry.live),suffix.stack.trans stack,
    suffix.dst.trans ((copied.gpr .x1 (by decide) (by decide)).trans ready.dst),?_,
    suffix.payload.trans ((copied.gpr .x2 (by decide) (by decide)).trans ready.payload),
    suffix.blocks.trans ((copied.gpr .x3 (by decide) (by decide)).trans ready.count),?_,?_,?_⟩
  · exact (congrFun suffix.saved ⟨12,by decide⟩).trans
      ((copied.gpr .x30 (by decide) (by decide)).trans ready.link)
  · rw [suffix.phase]; unfold paddingBlockCount; split <;> rfl
  · intro p n h
    rw [suffix.mem]
    exact suffix_readable c _ p n (copied.readable p n (ready.reads p n h))
  · intro p n
    rw [suffix.mem,suffix_writable,copied.writable,ready.writes]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem padding_paired {base s t data data'}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (same : PublicInputs s t) (size : data.size = data'.size) :
    ∃ out other, PairedExecution base s t out other ∧
      PaddingForTrace base s out data ∧ PaddingForTrace base t other data' := by
  have stack : stackBuffer s = stackBuffer t := by rw [stackBuffer,stackBuffer,same.stack]
  obtain ⟨h,h',headers,l,r⟩ := header_paired entry.code entry'.code entry.live entry'.live entry.pc entry'.pc
    entry.offsetRead entry'.offsetRead entry.lengthRead entry'.lengthRead same.stack same.source
  obtain ⟨z,z',zeroes,zl,zr⟩ := zero_padding_paired (header_code entry l) (header_code entry' r)
    (l.live.trans entry.live) (r.live.trans entry'.live) l.pc r.pc
    (stack_aligned h (by rw [l.stack]; exact entry.stackAligned))
    (stack_aligned h' (by rw [r.stack]; exact entry'.stackAligned))
    (fun i => by rw [l.mem,l.stack]; exact entry.stackWrites (8*i.val) 8 (by have := i.isLt; omega))
    (fun i => by rw [r.mem,r.stack]; exact entry'.stackWrites (8*i.val) 8 (by have := i.isLt; omega))
    (fun j hj => by rw [l.stack]; exact entry.codeFrame j hj) (by rw [l.stack,r.stack,stack])
  obtain ⟨a,a',setups,sl,sr⟩ := setup_paired (zeroed_code entry l zl) (zeroed_code entry' r zr)
    (zl.live.trans (l.live.trans entry.live)) (zr.live.trans (r.live.trans entry'.live)) zl.pc zr.pc
    (by rw [zl.stack,zr.stack,l.stack,r.stack,stack])
  have tl := tail_ready entry l zl sl
  have tr := tail_ready entry' r zr sr
  have tRight := tr.entry
  rw [← size] at tRight
  obtain ⟨c,c',copies,clPC,crPC,cl,cr⟩ := tail_copy_paired (Nat.mod_lt data.size (by decide))
    tl.entry tRight (by rw [tl.stack,tr.stack,stack]) (by rw [tl.tailPointer,tr.tailPointer,same.payload,size])
  have cr' : TailCopied a' c' (data'.size % 64) := by rw [← size]; exact cr
  have lcSP := cl.sp.trans tl.stack
  have rcSP := cr.sp.trans tr.stack
  have small := Nat.mod_lt data.size (show 0 < 64 by decide)
  obtain ⟨d,d',suffixes,dl,dr⟩ := suffix_paired (copy_code entry tl cl) (copy_code entry' tr cr')
    (cl.live.trans tl.entry.live) (cr.live.trans tr.entry.live) clPC crPC
    (by rw [cl.gpr .x17 (by decide) (by decide),tl.entry.rem])
    (by rw [cr.gpr .x17 (by decide) (by decide),tRight.rem]) small
    (stack_aligned c (by rw [lcSP]; exact entry.stackAligned))
    (stack_aligned c' (by rw [rcSP]; exact entry'.stackAligned))
    (by rw [cl.writable,cl.sp,tl.writes,tl.stack]; exact entry.stackWrites _ 1 (by omega))
    (by rw [cr.writable,cr.sp,tr.writes,tr.stack]; exact entry'.stackWrites _ 1 (by omega))
    (by rw [cl.writable,cl.sp,tl.writes,tl.stack]; exact entry.stackWrites _ 8 (lengthOffset_bounds _ small).2)
    (by rw [cr.writable,cr.sp,tr.writes,tr.stack]; exact entry'.stackWrites _ 8 (lengthOffset_bounds _ small).2)
    (fun j hj => by rw [lcSP]; exact entry.codeFrame j hj) (by rw [lcSP,rcSP,stack])
  have dr' : SuffixReady base c' d' (data'.size % 64) := by rw [← size]; exact dr
  exact ⟨d,d',headers.append (zeroes.append (setups.append (copies.append suffixes))),
    finish_suffix entry tl cl dl,finish_suffix entry' tr cr' dr'⟩

structure NativeResult (s out : Arm64.State) (data : ByteArray) : Prop where
  pc : out.pc = s.readReg64 .x30
  live : out.status = .Running
  stack : out.sp = s.sp
  status : out.readReg64 .x0 = 0
  digest : memoryBytes32 out.mem (s.readReg64 .x1) = (hash32 data).map UInt8.toBitVec
  frame : ∀ p, 128 ≤ (p - stackBuffer s).toNat →
    32 ≤ (p - s.readReg64 .x1).toNat → out.mem.cells p = s.mem.cells p
  fpStatus : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  saved : nonvolatile out = nonvolatile s

set_option maxRecDepth 8192 in
theorem native_observed (base : BitVec 64) (s : Arm64.State) (data : ByteArray)
    (entry : NativeEntry base s data) :
    ∃ out, ObservedExecution base s out true ∧ NativeResult s out data := by
  obtain ⟨pad, padRun, ready⟩ := padding_loaded base s data entry
  have lr : pad.readReg64 .x30 = s.readReg64 .x30 :=
    congrFun ready.saved ⟨12, by decide⟩
  obtain ⟨out, run, result⟩ := prepared_call base pad data entry.bound ready.code ready.pc ready.live
    ready.count ready.padding
    (fun j hj => by rw [ready.payload]; exact ready.readable _ _ (entry.fullReads j hj))
    (fun j hj => by rw [ready.stack]; exact ready.readable _ _ (entry.stackReads j hj))
    (fun i => by
      rw [ready.payload]
      exact (read_frame _ _ _ (ready.frame _ (entry.inputFrame i))).trans (entry.input i))
    ready.bytes
    (by rw [ready.dst, ready.writable]; exact entry.output)
    (by rw [ready.stack]; exact entry.stackAligned)
    (fun j hj => by rw [ready.dst]; exact entry.codeOutput j hj)
  refine ⟨out, chain padRun run, ⟨result.pc.trans lr, result.live, ?_, result.status,
    ?_, ?_, result.fpStatus.trans ready.fpsr,
      result.vectors.trans ready.vectors, result.threadPointer.trans ready.threadPointer,
      result.saved.trans ready.saved⟩⟩
  · rw [result.stack, ready.stack]
    simp only [stackBuffer, BitVec.sub_add_cancel]
  · rw [← ready.dst]
    exact result.digest
  · intro p stackSep dstSep
    rw [result.frame p (by rw [ready.dst]; exact dstSep), ready.frame p stackSep]

theorem native_call (base : BitVec 64) (s : Arm64.State) (data : ByteArray)
    (entry : NativeEntry base s data) :
    ∃ out, Arm64.Steps (program base) s out ∧ NativeResult s out data := by
  obtain ⟨out, trace, result⟩ := native_observed base s data entry
  exact ⟨out, trace.erase, result⟩

/-- FPCR is carried separately because the pinned CPU model has no FPCR field. -/
def runFramed (base : BitVec 64) (fuel : Nat) (s : Crypto.ARM64.CallFrame.State) :
    Option (Crypto.ARM64.CallFrame.State × List Event) :=
  (runObserved base fuel s.cpu).map fun (out, events) => (⟨out, s.fpcr⟩, events)

theorem native_framed_first_return (base : BitVec 64) (s : Crypto.ARM64.CallFrame.State)
    (data : ByteArray) (entry : NativeEntry base s.cpu data) :
    ∃ out events,
      runFramed base events.length s = some (out, events) ∧
      ObservedSteps base s.cpu out.cpu events true ∧
      NativeResult s.cpu out.cpu data ∧
      out.fpcr = s.fpcr ∧
      ∃ digest : Vector UInt8 32,
        memoryBytes32 out.cpu.mem (s.cpu.readReg64 .x1) = digest.map UInt8.toBitVec ∧
        EthLib.Base.packBytes digest = Spec.hash data := by
  obtain ⟨cpu, ⟨events, traced⟩, result⟩ := native_observed base s.cpu data entry
  refine ⟨⟨cpu, s.fpcr⟩, events, ?_, traced, result, rfl, ?_⟩
  · simp only [runFramed, traced.run _ (Nat.le_refl _), Option.map_some]
  · exact ⟨hash32 data, result.digest, EthLib.Cryptography.Hash.Sha256.hash32_eq_spec data entry.bound⟩


private theorem phases_entry {base s pad init data}
    (entry : NativeEntry base s data) (ready : PaddingForTrace base s pad data)
    (built : Initialized base pad init) :
    PhasesEntry base init (data.size / 64) (paddingBlockCount data) Spec.initial := by
  have source := (built.gpr .x2 (by decide) (by decide)).trans ready.payload
  refine ⟨⟨by have := entry.bound; omega,by rw [built.mem]; exact ready.code,built.pc,
    built.live.trans ready.live,(built.gpr .x3 (by decide) (by decide)).trans ready.count,
    built.key,?_,built.initial⟩,(built.gpr .x6 (by decide) (by decide)).trans ready.phase,?_⟩
  · intro j h
    rw [built.mem,source]
    exact ready.reads _ _ (entry.fullReads j h)
  · intro j h
    rw [built.mem,built.stack,ready.stack]
    exact ready.reads _ _ (entry.stackReads j h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1900000 in
theorem native_paired {base s t data data'}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (same : PublicInputs s t) (size : data.size = data'.size) :
    ∃ out other, PairedExecution base s t out other true ∧
      NativeResult s out data ∧ NativeResult t other data' := by
  have sp : stackBuffer s = stackBuffer t := by rw [stackBuffer,stackBuffer,same.stack]
  obtain ⟨pad,pad',padding,l,r⟩ := padding_paired entry entry' same size
  obtain ⟨init,init',initialization,il,ir⟩ := init_paired l.code r.code l.live r.live l.pc r.pc
    (by rw [l.stack,r.stack,sp])
  have phase : paddingBlockCount data = paddingBlockCount data' := by simp only [paddingBlockCount,size]
  have enter := phases_entry entry l il
  have enter' := phases_entry entry' r ir
  rw [← size,← phase] at enter'
  obtain ⟨positive,bound⟩ := Crypto.ARM64.Imported.paddingBlockCount_bounds data
  obtain ⟨sep,sep',loops,pl,pr⟩ := prepared_loops_paired enter enter' positive (by omega)
    (by rw [il.stack,ir.stack,l.stack,r.stack,sp])
    (by rw [il.gpr .x2 (by decide) (by decide),ir.gpr .x2 (by decide) (by decide),l.payload,r.payload,same.payload])
  have lDst := pl.digestAddress.trans ((il.gpr .x1 (by decide) (by decide)).trans l.dst)
  have rDst := pr.digestAddress.trans ((ir.gpr .x1 (by decide) (by decide)).trans r.dst)
  have lLink := pl.returnAddress.trans ((il.gpr .x30 (by decide) (by decide)).trans l.link)
  have rLink := pr.returnAddress.trans ((ir.gpr .x30 (by decide) (by decide)).trans r.link)
  obtain ⟨a,b,finished⟩ := return_paired pl.code pr.code pl.live pr.live pl.pc pr.pc
    (by rw [lDst,pl.mem,il.mem,l.writes]; exact entry.output)
    (by rw [rDst,pr.mem,ir.mem,r.writes]; exact entry'.output)
    (fun j hj => by rw [lDst]; exact entry.codeOutput j hj)
    (fun j hj => by rw [rDst]; exact entry'.codeOutput j hj)
    (by rw [pl.sp,pr.sp,il.stack,ir.stack,l.stack,r.stack,sp])
    (lDst.trans (same.destination.trans rDst.symm)) (lLink.trans (same.returns.trans rLink.symm))
  obtain ⟨events,traceL,traceR⟩ := padding.append (initialization.append (loops.append finished))
  obtain ⟨out,⟨levents,lrun⟩,lResult⟩ := native_observed base s data entry
  obtain ⟨other,⟨revents,rrun⟩,rResult⟩ := native_observed base t data' entry'
  obtain ⟨rfl,_⟩ := traceL.first_return_unique lrun
  obtain ⟨rfl,_⟩ := traceR.first_return_unique rrun
  exact ⟨a,b,⟨events,traceL,traceR⟩,lResult,rResult⟩

theorem native_serial_noninterference {base s t data data'}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (same : PublicInputs s t) (size : data.size = data'.size) (cost : Event → Nat) :
    ∃ out other left right,
      runObserved base left.length s = some (out,left) ∧
      runObserved base right.length t = some (other,right) ∧
      left = right ∧ (left.map cost).sum = (right.map cost).sum := by
  obtain ⟨out,other,⟨events,l,r⟩,_,_⟩ := native_paired entry entry' same size
  exact ⟨out,other,events,events,l.run _ (Nat.le_refl _),r.run _ (Nat.le_refl _),rfl,rfl⟩

end Crypto.ARM64.SHA
