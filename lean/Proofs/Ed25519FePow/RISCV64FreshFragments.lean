import Proofs.Ed25519FePow.RISCV64FreshMul
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation
import Proofs.RISCV64.Generated.SailEd25519FePowSquareCopyDecode
import Proofs.RISCV64.Generated.SailEd25519FePowJoinDecode

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm permitted_access_borrow)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace BorrowedInstruction PermittedNativeTrace
  segmentFromLoadedText forwardEven borrowedSegment_observed observePolyCode)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)

def codeWindow (start length : Nat) := (instructions.drop start).take length

theorem from_window {base : Addr} {s : CPU} (start size : Nat) (code : List Op)
    (text : CallerText instructions base 196 s) (even : base.toNat % 2 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 (byteLength (instructions.take start)))
    (within : byteLength (instructions.take start) + byteLength (codeWindow start size) + 2 ≤ 196)
    (packed : ∀ p ∈ codeWindow start size, ChunkPacked p)
    (rights : ∀ a ∈ dataEvents code s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    SegmentAccess (codeWindow start size) code s (execute code s) := by
  have split : instructions.take start ++ codeWindow start size ++ (instructions.drop start).drop size = instructions := by
    rw [List.append_assoc]
    unfold codeWindow
    rw [List.take_append_drop, List.take_append_drop]
  apply segmentFromLoadedText base (instructions.take start) (codeWindow start size) ((instructions.drop start).drop size)
    code pc ?_ (by rw [split]; exact text.loaded) 196 text.ram text.exec within packed
    (fun a h => (rights a h).1) (fun a h => (rights a h).2)
  rw [pc]
  apply forwardEven _ _ even
  have prefixes : ∀ n : Fin (instructions.length + 1), byteLength (instructions.take n.val) % 2 = 0 := by decide +kernel
  by_cases fit : start ≤ instructions.length
  · exact prefixes ⟨start, by omega⟩
  · rw [List.take_of_length_le (by omega)]
    simpa only [List.take_length] using prefixes ⟨instructions.length, by omega⟩

theorem trace_from_window {base : Addr} {s : CPU} {scope : BorrowScope} (start size : Nat) (code : List Op)
    (text : CallerText instructions base 196 s) (even : base.toNat % 2 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 (byteLength (instructions.take start)))
    (within : byteLength (instructions.take start) + byteLength (codeWindow start size) + 2 ≤ 196)
    (packed : ∀ p ∈ codeWindow start size, ChunkPacked p)
    (data : ∀ a ∈ dataEvents code s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (checked : checkFragment (codeWindow start size) 0 code = true)
    (valid : ((codeWindow start size).all fun chunk => (decodeChunk chunk).any validPoly) = true)
    (certificate : ∀ (m : Machine) j, DecodeProfile m → j < (codeWindow start size).length →
      ChunkImageDecodeAt polyInstruction decodeChunk (codeWindow start size) m j)
    (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode code s) (execute code s) :=
  borrowedSegment_observed (from_window start size code text even pc within packed data) checked valid certificate rights

theorem readonly_cell {base : Addr} {c : Invocation base} {s t : CPU} {events : List (List Access)}
    (trace : BorrowedSailTrace (scope base c.cpu).protected s events t)
    (rights : ScopedPermissions (scope base c.cpu) s.mem) (p : Addr)
    (outside : ¬ (scope base c.cpu).exclusive p) : t.mem.cells p = s.mem.cells p := by
  apply trace.keepsUnwritable
  cases h : ((s.mem.perm p).w && !(s.mem.perm p).x)
  · rfl
  · exact (outside (rights.write p h)).elim

theorem area_after {base : Addr} {c : Invocation base} {s t : CPU} {events : List (List Access)}
    (trace : BorrowedSailTrace (scope base c.cpu).protected s events t)
    {p : Addr} {n : Nat} (area : ByteArea s p n) : ByteArea t p n := by
  refine ⟨area.ram, area.aligned, ?_, ?_⟩
  · intro i fit
    exact trace.keepsRead _ _ (area.read i fit)
  · intro i fit
    change t.mem.allPerm (fun x => x.w && !x.x) _ _ = true
    rw [allPerm_eq_of_perm trace.permissions]
    exact area.write i fit

theorem ByteArea.readWord {s : CPU} {p : Addr} {n : Nat} (area : ByteArea s p n)
    (off : Nat) (fit : off + 8 ≤ n) (aligned : off % 8 = 0) :
    let a := Access.read (p + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  have word := area.slice off 8 fit aligned (by decide)
  refine ⟨?_, word.ram⟩
  change (((p + BitVec.ofNat 64 off).toNat % 8 == 0) && s.mem.canRead (p + BitVec.ofNat 64 off) 8) = true
  rw [word.aligned, word.readable]
  rfl

theorem ByteArea.writeWord {s : CPU} {p : Addr} {n : Nat} (area : ByteArea s p n)
    (off : Nat) (fit : off + 8 ≤ n) (aligned : off % 8 = 0) :
    let a := Access.write (p + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  have word := area.slice off 8 fit aligned (by decide)
  refine ⟨?_, word.ram⟩
  change (((p + BitVec.ofNat 64 off).toNat % 8 == 0) && s.mem.canWrite (p + BitVec.ofNat 64 off) 8) = true
  rw [word.aligned, word.writable]
  rfl

end Crypto.Ed25519.FePow.RISCV64
