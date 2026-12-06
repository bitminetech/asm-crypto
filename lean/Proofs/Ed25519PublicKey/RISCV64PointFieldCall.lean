import Proofs.Ed25519PublicKey.RISCV64FieldSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)

def PointCall.callCode (f : PointOperation) (call : PointCall) := call.prepare ++ [call.jal f]
def PointCall.callImage (f : PointOperation) (call : PointCall) :=
  (f.code.drop call.firstParcel).take (call.callCode f).length

def PointCall.entry (f : PointOperation) (call : PointCall) (s : CPU) :=
  (call.jal f).step (execute call.prepare s)

def PointCall.returned (f : PointOperation) (call : PointCall) (s : CPU) :=
  execute call.operation.program (call.entry f s)

theorem callCode_effect (f : PointOperation) (call : PointCall) (s : CPU) :
    execute (call.callCode f) s = call.entry f s := by
  rw [PointCall.callCode, execute_append]
  rfl

def argumentRight (call : PointCall) (s : CPU) : Addr :=
  match call.right with
  | .data src => src.address s
  | .twiceCoefficient => coefficientArgument call s

structure PointFieldEntered (f : PointOperation) (call : PointCall) (base : Addr) (s out : CPU) : Prop where
  next : out.pc = base + BitVec.ofNat 64 (f.fieldOffset call.operation)
  ret : out.reg 1#5 = base + BitVec.ofNat 64 call.callOffset + 4#64
  lhs : out.reg 11#5 = call.left.address s
  rhs : out.reg 12#5 = argumentRight call s
  dst : out.reg 10#5 = call.destination.address s
  mem : out.mem = s.mem
  kept : ∀ r, fieldKeeps r → out.reg r = s.reg r

theorem pointField_entered (f : PointOperation) (call : PointCall) (base : Addr) (s : CPU)
    (site : (execute call.prepare s).pc = base + BitVec.ofNat 64 call.callOffset) :
    PointFieldEntered f call base s (call.entry f s) := by
  let pre := execute call.prepare s
  let out := call.entry f s
  have context := prepare_context call s
  have jal := field_jal_target f call base pre site
  have all : pre.reg 10#5 = call.destination.address s ∧ pre.reg 11#5 = call.left.address s ∧
      pre.reg 12#5 = argumentRight call s := by
    cases arg : call.right with
    | data src => simpa only [argumentRight, arg] using prepare_data_args call src arg s
    | twiceCoefficient => simpa only [argumentRight, arg] using prepare_coefficient_arg call arg s
  refine ⟨jal.1, jal.2.1.trans (congrArg (· + 4#64) site), ?_, ?_, ?_,
    jal.2.2.1.trans context.mem, ?_⟩
  · exact (jal.2.2.2 _ (by decide)).trans all.2.1
  · exact (jal.2.2.2 _ (by decide)).trans all.2.2
  · exact (jal.2.2.2 _ (by decide)).trans all.1
  · intro r keep
    have safe : ∀ q : Crypto.RISCV64.Reg, fieldKeeps q → q ≠ 1#5 ∧ q ≠ 10#5 ∧ q ≠ 11#5 ∧ q ≠ 12#5 :=
      by decide +kernel
    have v := safe r keep
    exact (jal.2.2.2 _ v.1).trans (context.regs _ v.2.1 v.2.2.1 v.2.2.2)

structure PointFieldPlacement (f : PointOperation) (call : PointCall) (s : CPU) where
  branch : SegmentAccess (call.callImage f) (call.callCode f) s (execute (call.callCode f) s)
  field : SegmentAccess call.operation.image call.operation.program (call.entry f s) (call.returned f s)

theorem pointField_sail (f : PointOperation) (call : PointCall) (s : CPU)
    (placement : PointFieldPlacement f call s)
    (checked : checkFragment (call.callImage f) 0 (call.callCode f) = true)
    (supported : ((call.callImage f).all fun parcel => (decodeChunk parcel).any validPoly) = true)
    (decoded : ∀ m n, DecodeProfile m → n < (call.callImage f).length →
      ChunkImageDecodeAt polyInstruction decodeChunk (call.callImage f) m n) :
    NativePhase s (call.returned f s) := by
  have branch := SeedPhase.segment placement.branch checked supported decoded
  rw [callCode_effect] at branch
  exact (NativePhase.seed branch).trans (field_sail call.operation _ placement.field)

theorem pointField_borrowed (f : PointOperation) (call : PointCall) (s : CPU)
    (placement : PointFieldPlacement f call s)
    (checked : checkFragment (call.callImage f) 0 (call.callCode f) = true)
    (supported : ((call.callImage f).all fun parcel => (decodeChunk parcel).any validPoly) = true)
    (decoded : ∀ m n, DecodeProfile m → n < (call.callImage f).length →
      ChunkImageDecodeAt polyInstruction decodeChunk (call.callImage f) m n)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (call.returned f s) := by
  have branch := borrowedSegmentFromPermissions placement.branch checked supported decoded rights
  rw [callCode_effect] at branch
  exact branch.trans (field_borrowed call.operation _ placement.field (rights.preserved branch.permissions))

end Crypto.Ed25519.PublicKey.RISCV64
