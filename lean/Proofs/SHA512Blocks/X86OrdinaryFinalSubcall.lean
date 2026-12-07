import Proofs.SHA512Blocks.X86OrdinaryFinalDispatch
import Proofs.SHA512Blocks.MemoryWriteEncoding

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.SHA512Block.X86_64 (blockImage MachineSeedPath)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.X86_64 (byteView_read64 byteView_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE)

theorem ordinaryDigestImageByte {base : Val} {s stage : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    {extra : Bool} (caller : CallerEntry base s m extent auth)
    (prepared : FinalDigestDispatch base (logicalAuthority base s m extent) s stage extra) (p : Val)
    (inside : (callMemory base s extent).image.Contains p) :
    (digestCore extra stage).mem.read p = stage.mem.read p := by
  have away := imageUnwritable caller p inside
  exact (callReadOnly prepared.call p away).trans
    (pathKeepsByte ((MachineSeedPath.fragment prepared.buffers).trans
      (MachineSeedPath.fragment prepared.countArgs)) p away)

set_option maxRecDepth 8192 in
theorem ordinaryDigestSubcall {base : Val} {s stage : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    {extra : Bool} (caller : CallerEntry base s m extent auth)
    (prepared : FinalDigestDispatch base (logicalAuthority base s m extent) s stage extra)
    (image : ∀ p, (callMemory base s extent).image.Contains p → stage.mem.read p = s.mem.read p) :
    Subcall (digestCore extra stage) 1#64 := by
  let core := digestCore extra stage
  let count : Val := 1#64
  have geo := ordinaryFinalBlockGeometry caller prepared.geometry
  have canonicalCore (p : Val) (inScope : (owned core (snapshot core count)).protected p) : canonical p = true :=
    caller.canonical p (geo.2 p inScope)
  have imageByte (p : Val) (inImage : (callMemory base s extent).image.Contains p) : core.mem.read p = s.mem.read p :=
    (ordinaryDigestImageByte caller prepared p inImage).trans (image p inImage)
  have text : Crypto.X86_64.FieldReplay.loaded blockImage core.rip core := by
    rw [show core.rip = _ from prepared.geometry.pc]
    intro i fit
    have width : Crypto.Keccak256.byteLength blockImage = 1135 := by decide +kernel
    have bound := fit
    rw [width] at bound
    have inImage : (callMemory base s extent).image.Contains (base + 784#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 784 = 784#64 from rfl, ← BitVec.ofNat_add]
      exact imageOffset caller (784 + i) (by omega)
    exact (congrArg UInt8.ofBitVec (imageByte _ inImage)).trans (caller.image.compress i fit)
  have table (i : Fin 80) :
      core.mem.readSize .q ((constants core).base + wordOffset i.val) = roundConstant i := by
    have tablePC : (constants core).base = base + 1920#64 := by
      change core.rip + 1136#64 = _
      rw [show core.rip = _ from prepared.geometry.pc, BitVec.add_assoc]
      rfl
    rw [tablePC, ← caller.image.constants i, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    simp only [wordOffset, BitVec.add_assoc]
    rw [← BitVec.ofNat_add, ← show BitVec.ofNat 64 1920 = 1920#64 from rfl, ← BitVec.ofNat_add]
    exact congrArg (fun b => some (none, b)) (imageByte _ (imageOffset caller (1920 + (8 * i.val + j.val)) (by omega)))
  refine ⟨⟨geo.1, fun p inCode => canonicalCore p (.inl (.inr (.inr (.inl inCode)))), ?_, ?_,
    prepared.live, ?_, ?_, table⟩, text, canonicalCore⟩
  · rw [show core.regs.get .rsp = _ from prepared.geometry.stack, BitVec.toNat_add, BitVec.toNat_sub]
    have align := caller.stackAlignment
    change (((2^64 - 336 + (s.regs.get .rsp).toNat) % 2^64 + 8) % 2^64) % 16 = 0
    omega
  · rw [show core.regs.get .rsp = _ from prepared.geometry.stack, BitVec.toNat_sub]
    have available := caller.stackSpace
    have bounded := (s.regs.get .rsp).isLt
    change 696 ≤ (2^64 - 336 + (s.regs.get .rsp).toNat) % 2^64
    omega
  · rw [prepared.ret, BitVec.add_assoc, ← show BitVec.ofNat 64 496 = 496#64 from rfl, ← BitVec.ofNat_add]
    have fit : digestCallOffset extra ≤ 163 := by cases extra <;> decide
    exact caller.canonical _ (.inl (.inl (.inr (imageOffset caller (496 + (digestCallOffset extra + 5)) (by omega)))))
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      change core.mem.read ((addresses core).hash + BitVec.ofNat 64 i.val) =
        (readBytes (Crypto.X86_64.byteView core.mem) (addresses core).hash 64)[i.val].toBitVec
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
    · intro i
      change core.mem.read ((addresses core).data + BitVec.ofNat 64 i.val) =
        (readBytes (Crypto.X86_64.byteView core.mem) (addresses core).data 128)[i.val].toBitVec
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
    · intro i
      have value : (Crypto.X86_64.byteView core.mem).read64 (addresses core).count = count := by
        rw [← byteView_read64]
        exact prepared.count
      have bytes := read64_bytes (Crypto.X86_64.byteView core.mem) (addresses core).count
      rw [value] at bytes
      change core.mem.read ((addresses core).count + BitVec.ofNat 64 i.val) = (toLE 8 count.toNat)[i.val].toBitVec
      rw [bytes]
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]

structure FinalPrivateGaps (root : Cpu) (p : Val) : Prop where
  call : 8 ≤ (p - (root.regs.get .rsp - 336#64)).toNat
  count : 8 ≤ (p - (root.regs.get .rsp - 328#64)).toNat
  save : 48 ≤ (p - (root.regs.get .rsp - 320#64)).toNat
  compressor : 696 ≤ (p - (root.regs.get .rsp - 1032#64)).toNat
  digestState : 64 ≤ (p - (root.regs.get .rsp - 264#64)).toNat
  buffer : 128 ≤ (p - (root.regs.get .rsp - 192#64)).toNat

set_option maxRecDepth 8192 in
theorem ordinaryDigestReturnKeepsByte {base : Val} {root stage : Cpu} {rights : Authority} {extra : Bool}
    (placed : FinalDigestDispatch base rights root stage extra) (sub : Subcall (digestCore extra stage) 1#64)
    (before : stage.ms = none) (stack : stage.regs.get .rsp = root.regs.get .rsp - 328#64)
    (p : Val) (gaps : FinalPrivateGaps root p) :
    (returned 1 (digestCore extra stage)).mem.read p = stage.mem.read p := by
  let core := digestCore extra stage
  have localStack : Crypto.Poly1305.X86_64.callerStack core 648#64 = root.regs.get .rsp - 1032#64 := by
    unfold Crypto.Poly1305.X86_64.callerStack
    rw [show core.regs.get .rsp = _ from placed.geometry.stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have state : Crypto.SHA512Block.X86_64.hashAddress core = root.regs.get .rsp - 264#64 := placed.geometry.state
  exact (sub.result.outside p (by rw [localStack]; exact gaps.compressor)
    (by rw [state]; exact gaps.digestState)).trans (digestKeepsOther placed before stack p gaps.count gaps.call)

end Crypto.SHA512Blocks.X86_64.Caller
