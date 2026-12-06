import Proofs.Ed25519PublicKey.RISCV64FieldAdmission
import Proofs.Ed25519PublicKey.RISCV64PointCallSchedule
import Proofs.Ed25519PublicKey.RISCV64SHAUpdateControlAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Keccak256 (byteLength)

def pointCoreExtent : PointOperation → Nat
  | .addition => 502
  | .doubling => 304

private theorem fieldSetupNoData (a : DataArg) (r : Crypto.RISCV64.Reg) (s : CPU) :
    dataEvents [a.setup r] s = [] := by
  cases a <;> simp only [DataArg.setup, DataArg.offset, DataArg.base] <;>
    split <;> rfl

private theorem fieldPrepareNoData (c : PointCall) (s : CPU) : dataEvents c.prepare s = [] := by
  have pre :
      dataEvents [c.destination.setup 10#5, c.left.setup 11#5] s = [] := by
    change dataEvents ([c.destination.setup 10#5] ++ [c.left.setup 11#5]) s = _
    rw [dataEvents_append, fieldSetupNoData, fieldSetupNoData]
    rfl
  unfold PointCall.prepare
  rw [dataEvents_append, pre, List.nil_append]
  cases r : c.right
  · exact fieldSetupNoData _ _ _
  · rfl

private theorem fieldCallNoData (f : PointOperation) (c : PointCall) (s : CPU) :
    dataEvents (c.callCode f) s = [] := by
  unfold PointCall.callCode
  rw [dataEvents_append, fieldPrepareNoData]
  rfl

private theorem fieldCallPacking (f : PointOperation) (i : Fin f.callCount) :
    ((f.code.take (f.callAt i.val).firstParcel) ++ fieldCallImage f i.val ++
      f.code.drop ((f.callAt i.val).firstParcel + (fieldCallCode f i.val).length)) = f.code ∧
    byteLength (f.code.take (f.callAt i.val).firstParcel) = callStart f i.val ∧
    callStart f i.val + byteLength (fieldCallImage f i.val) + 2 ≤ pointCoreExtent f ∧
    (∀ chunk ∈ fieldCallImage f i.val, ChunkPacked chunk) ∧ callStart f i.val % 2 = 0 := by
  revert i
  cases f <;> unfold ChunkPacked <;> decide +kernel

set_option maxRecDepth 8192 in
theorem pointFieldBranch_fromText {f : PointOperation} {base : Addr} {s : CPU}
    (i : Fin f.callCount) (text : CallerText f.code base (pointCoreExtent f) s)
    (pc : s.pc = base + BitVec.ofNat 64 (callStart f i.val)) (even : base.toNat % 2 = 0) :
    SegmentAccess (fieldCallImage f i.val) (fieldCallCode f i.val) s
      (execute (fieldCallCode f i.val) s) := by
  let lead := f.code.take (f.callAt i.val).firstParcel
  let tail := f.code.drop ((f.callAt i.val).firstParcel + (fieldCallCode f i.val).length)
  have h := fieldCallPacking f i
  have offset : byteLength lead = callStart f i.val := h.2.1
  have entryEven : s.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base (callStart f i.val) even h.2.2.2.2
  apply segmentFromLoadedText base lead (fieldCallImage f i.val) tail (fieldCallCode f i.val)
    (by rw [offset]; exact pc) entryEven (by rw [show lead ++ fieldCallImage f i.val ++ tail = _ from h.1]; exact text.loaded)
    _ text.ram text.exec (by rw [offset]; exact h.2.2.1) h.2.2.2.1
  · intro a data
    rw [show dataEvents (fieldCallCode f i.val) s = [] from fieldCallNoData f (f.callAt i.val) s] at data
    cases data
  · intro a data
    rw [show dataEvents (fieldCallCode f i.val) s = [] from fieldCallNoData f (f.callAt i.val) s] at data
    cases data

end Crypto.Ed25519.PublicKey.RISCV64
