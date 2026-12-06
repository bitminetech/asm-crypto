import Proofs.SHA512OneShot.X86CallerPreparedLength
import Proofs.SHA512OneShot.X86WrittenLength

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (lastPadBlock firstPadBlock tailCount)
open Crypto.SHA512Block.X86_64 (finalLengthReady finalLengthDone finalLengthStore_effect digestAddress hashAddress)
open Crypto.X86_64 (byteView byteView_read read64_write64)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open EthLib.Base.ByteOrder (toBE)

private theorem callTarget {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (off : Nat) (within : off < 2512) :
    canonical (base + BitVec.ofNat 64 off) = true :=
  call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid off within))))

private theorem wireCount {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : ((BitVec.ofNat 64 m.bytes.size) &&& 127#64).toNat = m.bytes.size % 128 := by
  rw [tailCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.memory.countFits]

private theorem lastBytesFromLength {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    blockFromBytes (byteView (finalLengthDone (callerPreparedLength s m)).mem)
      ((callerPreparedLength s m).regs.get .r12) = lastPadBlock m.bytes.data := by
  let t := callerPreparedLength s m
  let pad := callerPadded s m
  let count := BitVec.ofNat 64 m.bytes.size
  let buf := s.regs.get .rsp - 264#64 + 72#64
  have stage := callerPreparedLength_site call
  have padded := callerPaddedResult call
  have original := callerFinalizeSite call
  have padBuf : pad.regs.get .r12 = buf := (callerPadRegisters call).buffer.trans (congrArg (· + 72#64) original.context)
  have mem := finalLength_memory t count stage.live stage.count
  have prefixByte (j : Nat) (within : j < 112) :
      (byteView (finalLengthDone t).mem).read8 (t.regs.get .r12 + BitVec.ofNat 64 j) =
        t.mem.read (t.regs.get .r12 + BitVec.ofNat 64 j) := by
    rw [mem, ← byteView_read t.mem]
    apply read8_of_cell
    apply encodedLength_outside
    rw [← BitVec.sub_sub, BitVec.add_comm (t.regs.get .r12), BitVec.add_sub_cancel]
    exact (show ∀ j : Fin 112, 16 ≤ (BitVec.ofNat 64 j.val - 112#64).toNat by decide +kernel) ⟨j, within⟩
  have fitted : count.toNat = m.bytes.size :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt call.memory.countFits)
  change blockFromBytes (byteView (finalLengthDone t).mem) (t.regs.get .r12) = _
  apply lastPad_fromOctets
  · intro short
    have isShort : (count &&& 127#64).toNat < 112 := by rw [wireCount call]; exact short
    have kept : t.mem = pad.mem := stage.memory.short isShort
    refine ⟨?_, ?_, ?_⟩
    · intro j inMsg
      have native : j < count.toNat % 128 := by rw [fitted]; exact inMsg
      rw [prefixByte j (inMsg.trans short), kept, show t.regs.get .r12 = buf from stage.buffer]
      have tail := padded.tail j native
      rw [original.context] at tail
      rw [show pad.mem.read (buf + BitVec.ofNat 64 j) = _ from tail]
      exact callerFinalizeTail call j inMsg
    · rw [prefixByte _ short, kept, show t.regs.get .r12 = buf from stage.buffer]
      have marker := padded.marker
      rw [original.context, fitted] at marker
      exact marker
    · intro j past before
      rw [prefixByte j before, kept, show t.regs.get .r12 = buf from stage.buffer]
      have native : count.toNat % 128 < j := by rw [fitted]; exact past
      have zero := padded.zeros j native (before.trans (by decide))
      rw [original.context] at zero
      exact zero
  · intro long j inBuf
    have isLong : 112 ≤ (count &&& 127#64).toNat := by rw [wireCount call]; exact long
    rw [prefixByte j inBuf, show t.regs.get .r12 = buf from stage.buffer, ← padBuf]
    exact stage.memory.zeros isLong j inBuf
  · intro i
    rw [mem, BitVec.ofNat_add, ← BitVec.add_assoc]
    have bytes := encodedLength_bytes (byteView t.mem) (t.regs.get .r12 + 112#64) count i
    rw [fitted] at bytes
    exact congrArg UInt8.ofBitVec bytes |>.trans (UInt8.ofBitVec_toBitVec _)

set_option maxRecDepth 8192 in
theorem callerFinalDigestInput {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    FinalDigestInput (callerPreparedLength s m) (BitVec.ofNat 64 m.bytes.size) (lastPadBlock m.bytes.data) := by
  let t := callerPreparedLength s m
  let written := finalLengthDone t
  let inner := lastEntry t
  let count := BitVec.ofNat 64 m.bytes.size
  let buf := s.regs.get .rsp - 264#64 + 72#64
  have stage := callerPreparedLength_site call
  have read := lengthRead_effect t stage.live count stage.count
  have done := finalLengthStore_effect (finalLengthReady t) read.live
  have writtenPC : written.rip = base + 540#64 := by
    rw [show written.rip = _ from done.pc, read.pc, stage.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have linked : canonical (t.rip + 163#64) = true := by
    rw [stage.pc, BitVec.add_assoc]
    exact callTarget call 672 (by decide)
  have kept (r : GPR) (notA : r ≠ .rax) (notD : r ≠ .rdx) : written.regs.get r = t.regs.get r :=
    length_keepsReg t stage.live count stage.count r notA notD
  have native := finalCall_effect written 116#64 done.live (by
    rw [writtenPC, BitVec.add_assoc, BitVec.add_assoc]; exact callTarget call 672 (by decide))
  have innerPC : inner.rip = base + 672#64 := by
    rw [show inner.rip = _ from native.cursor, writtenPC, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have innerSource : inner.regs.get .rsi = t.regs.get .r12 := native.buffer.trans (kept _ (by decide) (by decide))
  have innerStack : inner.regs.get .rsp = s.regs.get .rsp - 336#64 := by
    rw [show inner.regs.get .rsp = _ from native.stack, kept _ (by decide) (by decide), stage.stack,
      BitVec.sub_sub]; rfl
  have pushed : inner.mem = written.mem.writeSize .q (s.regs.get .rsp - 336#64) (base + 556#64) := by
    rw [show inner.mem = _ from native.memory, kept _ (by decide) (by decide), stage.stack, BitVec.sub_sub,
      writtenPC, BitVec.add_assoc]
    rfl
  have lengthMem := finalLength_memory t count stage.live stage.count
  have outsideLink (p : Val) (apart : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) :
      8 ≤ (p - (s.regs.get .rsp - 336#64)).toNat := by
    have atFrame : s.regs.get .rsp - 336#64 = s.regs.get .rsp - 1032#64 + 696#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [atFrame]
    exact frameOffset p _ 696 1032 8 (by decide) (by decide) apart
  have words : blockFromBytes (byteView inner.mem) (inner.regs.get .rsi) = lastPadBlock m.bytes.data := by
    rw [innerSource]
    refine Eq.trans (blockFromBytes_cells inner.mem written.mem _ ?_) (lastBytesFromLength call)
    intro j hj
    rw [pushed]
    apply store64_outside
    rw [stage.buffer, BitVec.add_assoc, moveBase, ← BitVec.add_assoc]
    change 8 ≤ (144#64 + BitVec.ofNat 64 j).toNat
    rw [BitVec.toNat_add, show (144#64).toNat = 144 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : 144 + j < 2^64)]
    omega
  have compressor : CompressorInput inner [lastPadBlock m.bytes.data] := by
    refine finalCompressor_admission call _ ⟨innerPC, innerStack,
      native.hash.trans ((kept _ (by decide) (by decide)).trans stage.context), innerSource.trans stage.buffer,
      native.one, native.live, ?_, ?_, words⟩
    · rw [pushed, innerStack, read64_write64]
      exact callTarget call 556 (by decide)
    · intro p outside
      rw [pushed, store64_outside _ _ _ _ (outsideLink p outside)]
      have keptByte : written.mem.read p = t.mem.read p := by
        rw [← byteView_read, lengthMem, ← byteView_read t.mem]
        apply read8_of_cell
        apply encodedLength_outside
        rw [stage.buffer, BitVec.add_assoc]
        have addr : s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + 768#64 := by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        rw [addr, BitVec.add_assoc]
        exact frameOffset p _ 952 1032 16 (by decide) (by decide) outside
      exact keptByte.trans (stage.outside p outside)
  refine ⟨stage.live, stage.count, linked, compressor, ?_⟩
  intro i j
  rw [stage.context, stage.output]
  let p := s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  apply caller_outside_delta (callMemory base s extent).digest call.memory.digestValid p
  intro digest
  apply call.memory.digestFrame p
  refine ⟨digest, ?_⟩
  have loc : s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 768 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  unfold p
  rw [loc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.memory.frameValid _ (by
    change 768 + (8 * i.val + j.val) < 1032
    have := i.isLt
    have := j.isLt
    omega)

end Crypto.SHA512OneShot.X86_64
