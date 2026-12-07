import Proofs.SHA512Blocks.X86OrdinaryBlockMemory
import Proofs.SHA512Blocks.X86Subcall
import Proofs.SHA512Blocks.MemoryWriteEncoding

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE)
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.SHA512Block.X86_64 (blockImage seedCall_replays)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView_read byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)

theorem imageUnwritable {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val)
    (inside : (callMemory base s extent).image.Contains p) :
    ¬ (logicalAuthority base s m extent).writable p := by
  intro written
  rcases written with digest | frame
  · exact caller.memory.digestImage p ⟨digest, inside⟩
  · exact caller.memory.frameImage p ⟨frame, inside⟩

theorem imageOffset {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (k : Nat) (fits : k < 2624) :
    (callMemory base s extent).image.Contains (base + BitVec.ofNat 64 k) :=
  caller_region_contains_offset _ caller.memory.imageValid k fits

theorem ordinaryBlockImageByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64) (p : Val)
    (inside : (callMemory base s extent).image.Contains p) :
    (compressorEntry (updateEntry s)).mem.read p = s.mem.read p :=
  ordinaryBlockReadOnly caller nonzero p (caller.memory.frame_outside (.inr (.inr inside)))
    (imageUnwritable caller p inside)

set_option maxRecDepth 8192 in
theorem ordinaryBlockLoaded {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64) :
    let core := compressorEntry (updateEntry s)
    loaded blockImage core.rip core := by
  let core := compressorEntry (updateEntry s)
  have site := ordinaryBlockDispatch caller nonzero
  change loaded blockImage core.rip core
  rw [show core.rip = _ from site.pc]
  intro i fit
  have width : Crypto.Keccak256.byteLength blockImage = 1135 := by decide +kernel
  have bound := fit
  rw [width] at bound
  have inside : (callMemory base s extent).image.Contains (base + 784#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 784 = 784#64 from rfl, ← BitVec.ofNat_add]
    exact imageOffset caller _ (by omega)
  exact (congrArg UInt8.ofBitVec (ordinaryBlockImageByte caller nonzero _ inside)).trans
    (caller.image.compress i fit)

set_option maxRecDepth 8192 in
theorem ordinaryBlockConstants {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64) (i : Fin 80) :
    let core := compressorEntry (updateEntry s)
    core.mem.readSize .q ((constants core).base + wordOffset i.val) = roundConstant i := by
  let core := compressorEntry (updateEntry s)
  have site := ordinaryBlockDispatch caller nonzero
  have loc : (constants core).base = base + 1920#64 := by
    change core.rip + 1136#64 = _
    rw [show core.rip = _ from site.pc, BitVec.add_assoc]
    rfl
  change core.mem.readSize .q ((constants core).base + wordOffset i.val) = roundConstant i
  rw [loc, ← caller.image.constants i, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  simp only [wordOffset, BitVec.add_assoc]
  rw [← BitVec.ofNat_add, ← show BitVec.ofNat 64 1920 = 1920#64 from rfl, ← BitVec.ofNat_add]
  exact congrArg (fun b => some (none, b))
    (ordinaryBlockImageByte caller nonzero _ (imageOffset caller (1920 + (8 * i.val + j.val)) (by omega)))

set_option maxRecDepth 8192 in
theorem ordinaryBlockSubcall {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64) :
    Subcall (compressorEntry (updateEntry s)) (blockCount (updateEntry s)) := by
  let core := compressorEntry (updateEntry s)
  let n := blockCount (updateEntry s)
  let ready := fullCall (fullPrepared (updateEntry s))
  have site := ordinaryBlockDispatch caller nonzero
  have geo := ordinaryBlockGeometryScoped caller nonzero
  have canonicalCore (p : Val) (inScope : (owned core (snapshot core n)).protected p) : canonical p = true :=
    caller.canonical p (geo.2 p inScope)
  have returnWord : core.mem.readSize .q (core.regs.get .rsp) = base + 354#64 := by
    have direct := seedCall_replays update (base + 176#64) _ ready 173 430#64 (by decide) fullDecode.2.2.2 site.call
    have actual : core.mem.readSize .q (core.regs.get .rsp) = ready.rip + 5#64 := direct.returnWord
    rw [actual, show ready.rip = _ from site.call.site, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  refine ⟨⟨geo.1, fun p inCode => canonicalCore p (.inl (.inr (.inr (.inl inCode)))), ?_, ?_,
    site.live, ?_, ?_, ordinaryBlockConstants caller nonzero⟩, ordinaryBlockLoaded caller nonzero, canonicalCore⟩
  · rw [show core.regs.get .rsp = _ from site.stack, BitVec.toNat_add, BitVec.toNat_sub]
    have aligned := caller.stackAlignment
    change (((2^64 - 336 + (s.regs.get .rsp).toNat) % 2^64 + 8) % 2^64) % 16 = 0
    omega
  · rw [show core.regs.get .rsp = _ from site.stack, BitVec.toNat_sub]
    have available := caller.stackSpace
    have bounded := (s.regs.get .rsp).isLt
    change 696 ≤ (2^64 - 336 + (s.regs.get .rsp).toNat) % 2^64
    omega
  · rw [returnWord]
    exact caller.canonical _ (.inl (.inl (.inr (imageOffset caller 354 (by decide)))))
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      change core.mem.read ((addresses core).hash + BitVec.ofNat 64 i.val) =
        (readBytes (Crypto.X86_64.byteView core.mem) (addresses core).hash 64)[i.val].toBitVec
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
    · intro i
      change core.mem.read ((addresses core).data + BitVec.ofNat 64 i.val) =
        (readBytes (Crypto.X86_64.byteView core.mem) (addresses core).data (128 * n.toNat))[i.val].toBitVec
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
    · intro i
      have count : (Crypto.X86_64.byteView core.mem).read64 (addresses core).count = n := by
        rw [← byteView_read64]
        exact site.countValue
      have bytes := read64_bytes (Crypto.X86_64.byteView core.mem) (addresses core).count
      rw [count] at bytes
      change core.mem.read ((addresses core).count + BitVec.ofNat 64 i.val) = (toLE 8 n.toNat)[i.val].toBitVec
      rw [bytes]
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]

end Crypto.SHA512Blocks.X86_64.Caller
