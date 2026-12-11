import Proofs.Ed25519PointAdd.RISCV64Caller
import Proofs.Ed25519PointAdd.RISCV64Call

namespace Crypto.Ed25519.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText
  BorrowedSailTrace borrowedSegment_observed observePolyCode forwardEven)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)

def callLead (i : Cursor) := instructions.take (callIndex i)
def callRest (i : Cursor) := instructions.drop (callIndex i + if i.val = 7 then 5 else 4)

structure CallCertificate (i : Cursor) : Prop where
  split : callLead i ++ callImage i ++ callRest i = instructions
  offset : byteLength (callLead i) = callStart i
  padding : byteLength (callLead i) + byteLength (callImage i) + 2 ≤ 502
  packed : ∀ parcel ∈ callImage i, ChunkPacked parcel
  checked : checkFragment (callImage i) 0 (callCode i) = true
  valid : ((callImage i).all fun parcel => (decodeChunk parcel).any validPoly) = true
  even : callStart i % 2 = 0
  length : (callImage i).length = if i.val = 7 then 5 else 4

set_option maxRecDepth 8192 in
theorem callCertificate (i : Cursor) : CallCertificate i := by
  fin_cases i <;> constructor <;> (try unfold ChunkPacked) <;> decide +kernel

theorem callDecode (i : Cursor) (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < (callImage i).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (callImage i) m n := by
  have length : instructions.length = 167 := by decide +kernel
  have fit := i.isLt
  have small := (callCertificate i).length
  have nSmall : n < (if i.val = 7 then 5 else 4) := small ▸ bound
  have inWhole : callIndex i + n < instructions.length := by
    unfold callIndex
    rw [length]
    split <;> split at nSmall <;> omega
  have agrees := wholeDecode m profile (callIndex i + n) inWhole
  have chunk : (callImage i)[n]! = instructions[callIndex i + n]! := by
    rw [getElem!_pos (callImage i) n bound, getElem!_pos instructions (callIndex i + n) inWhole]
    exact List.getElem_take.trans List.getElem_drop
  unfold ChunkImageDecodeAt at agrees ⊢
  simpa only [chunk] using agrees

theorem call_placement {base : Addr} {s : CPU} (i : Cursor)
    (loaded : CallerText instructions base 502 s) (pc : s.pc = base + BitVec.ofNat 64 (callStart i))
    (even : base.toNat % 2 = 0) :
    SegmentAccess (callImage i) (callCode i) s (execute (callCode i) s) := by
  have c := callCertificate i
  have none (a : Access) (h : a ∈ dataEvents (callCode i) s) : False := by
    rw [(callRegisters s i).clean] at h
    exact List.not_mem_nil h
  exact segmentFromLoadedText base (callLead i) (callImage i) (callRest i) (callCode i)
    (by rwa [c.offset])
    (pc.symm ▸ forwardEven _ _ even c.even)
    (by rw [c.split]; exact loaded.loaded) 502 loaded.ram loaded.exec c.padding c.packed
    (fun a h => (none a h).elim) (fun a h => (none a h).elim)

theorem call_path {base root : Addr} {s : CPU} (i : Cursor)
    (c : Invocation root) (loaded : CallerText instructions base 502 s)
    (pc : s.pc = base + BitVec.ofNat 64 (callStart i)) (even : base.toNat % 2 = 0)
    (rights : ScopedPermissions (borrow root c.cpu) s.mem) :
    BorrowedSailTrace (borrow root c.cpu).protected s (observePolyCode (callCode i) s)
      (execute (callCode i) s) := by
  have cert := callCertificate i
  exact borrowedSegment_observed (call_placement i loaded pc even) cert.checked cert.valid (callDecode i) rights

end Crypto.Ed25519.PointAdd.RISCV64
