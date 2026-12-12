import Proofs.Ed25519Sign.X86Expand
import Proofs.Ed25519Sign.X86PointMul
import Proofs.Ed25519Sign.X86Encode
import Proofs.Ed25519Sign.X86Digest
import Proofs.Ed25519Sign.X86Sum
import Proofs.Ed25519Sign.X86CopyR
import Proofs.Ed25519Sign.X86Return

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.Reference (ByteList)
open Crypto.X86_64 (Event savedReg)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure RootInput (profile : LinkProfile) (base : Val) (scope : BorrowScope) (s : Cpu)
    extends EntryInput profile base scope s where
  pointText : Multiply.Text base scope s physical
  point : Multiply.BasePoint base scope s physical
  encodeText : Encode.Text base scope physical s
  scalarText : Reduction.Resources base scope physical s
  digestText : Digest.Text profile base scope physical s
  message : ByteList
  extent : Nat
  descriptor : Digest.Message scope physical s (s.regs.get .rsi) message extent
  hashRange : 64 + message.bytes.size < 2^64
  signature : Sum.Signature toEntryInput
  returnValid : (returnWord s).Valid
  returnOwned : ∀ p, (returnWord s).Contains p → scope.shared p
  returnRead : ∀ p, (returnWord s).Contains p → physical.readable p
  returnCanonical : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

abbrev savedArea (s : Cpu) := regionSlice (frame s) 1664 48

structure Cursor (base : Val) (initial now : Cpu) (offset : Nat) : Prop where
  pc : now.rip = base + BitVec.ofNat 64 offset
  live : now.ms = none
  stack : now.regs.get .rsp = initial.regs.get .rsp - 536#64
  message : now.regs.get .rbx = initial.regs.get .rsi
  signature : now.regs.get .rbp = initial.regs.get .rdx
  modulus : now.regs.get .r12 = modulusBase base
  saved : ∀ p, (savedArea initial).Contains p → now.mem.read p = (entered initial).mem.read p

theorem Cursor.afterExpand {profile base scope initial s} (c : EntryInput profile base scope initial)
    (out : Expanded c s) : Cursor base initial s 38 := by
  refine ⟨out.pc, out.live, out.stack, out.message, out.signature, out.modulus, ?_⟩
  intro p inSave
  have apart (off n : Nat) (fit : off+n ≤ 1664) :
      ¬ (regionSlice (frame initial) off n).Contains p :=
    fun h => Crypto.HMACSHA256.regionSlices_disjoint _ off n 1664 48 c.frameValid fit
      (by change 1664+48 ≤ 1712; decide) p ⟨h, inSave⟩
  exact out.frame p (apart 8 1160 (by decide)) (apart 1168 8 (by decide)) (apart 1176 64 (by decide))

theorem Cursor.next {base initial before after off next}
    (c : Cursor base initial before off)
    (pc : after.rip = base + BitVec.ofNat 64 next) (live : after.ms = none)
    (sp : after.regs.get .rsp = before.regs.get .rsp)
    (callee : ∀ i : Fin 6, after.regs.get (savedReg i) = before.regs.get (savedReg i))
    (save : ∀ p, (savedArea initial).Contains p → after.mem.read p = before.mem.read p) :
    Cursor base initial after next :=
  ⟨pc, live, sp.trans c.stack, (callee ⟨0, by decide⟩).trans c.message,
    (callee ⟨1, by decide⟩).trans c.signature, (callee ⟨2, by decide⟩).trans c.modulus,
    fun p h => (save p h).trans (c.saved p h)⟩

theorem Cursor.keepsDispatch {profile base scope initial s stage}
    (c : EntryInput profile base scope initial) (r : Cursor base initial s (stageStart stage))
    (target : canonical (childBase base stage) = true)
    (p : Val) (inside : (savedArea initial).Contains p) :
    (childEntry stage s).mem.read p = s.mem.read p := by
  apply c.dispatchKeeps stage r.stack r.pc r.live target p
  intro h
  exact Crypto.HMACSHA256.regionSlices_disjoint _ 1168 8 1664 48 c.frameValid
    (by decide) (by change 1664+48 ≤ 1712; decide) p ⟨h, inside⟩

theorem Cursor.sameStack {base s t initial other off off'}
    (c : Cursor base initial s off) (d : Cursor base other t off')
    (h : initial.regs.get .rsp = other.regs.get .rsp) : s.regs.get .rsp = t.regs.get .rsp := by
  rw [c.stack, d.stack, h]

theorem destination_target {profile base scope initial}
    (c : EntryInput profile base scope initial)
    {s addr bytes} (text : Encode.CodeResources scope c.physical s addr bytes)
    (nonempty : 0 < byteLength bytes) : canonical addr = true := by
  have atStart := caller_region_contains_offset _ text.valid 0 nonempty
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at atStart
  exact c.canonical _ (.inl (text.owned _ atStart))

end Crypto.Ed25519.Sign.X86_64
