import Proofs.Ed25519PointEncode.RISCV64FieldAreas

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside disjointSlices alignedOffset)

local notation "freezeCode" => Crypto.Ed25519.Freeze.RISCV64.Standard.codeRegion
local notation "freezeInput" => Crypto.Ed25519.Freeze.RISCV64.Standard.inputAddr
local notation "freezeOutput" => Crypto.Ed25519.Freeze.RISCV64.Standard.resultAddr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
def freezeCaller {base : Addr} {c : Invocation base} {s : CPU}
    (aligned : base.toNat % 8 = 0) (x : Bool) (tail : FieldTail c (freezeStage x) s) :
    Crypto.Ed25519.Freeze.RISCV64.Standard.Invocation (freezeBase base) := by
  let u := execute (freezeStage x).code s
  have source := freezeSource x tail
  have result := freezeDestination x tail
  have inSpan : looseOffset x + 32 ≤ 480 := by cases x <;> decide
  have outSpan : canonicalOffset x + 32 ≤ 480 := by cases x <;> decide
  have inArea := tail.stackSlice inSpan (by cases x <;> decide) (by decide : 0 < 32)
  have outArea := tail.stackSlice outSpan (by cases x <;> decide) (by decide : 0 < 32)
  have landing : u.pc = freezeBase base := by
    have effect := tail.enterPC
    cases x <;> exact effect
  have text := tail.codeSurvives tail.freeze
  refine {
    cpu := u
    pc := landing
    code := text.loaded
    baseAligned := alignedOffset _ _ aligned (by decide)
    stackAligned := tail.enterAligned
    resultAligned := ?_
    inputAligned := ?_
    returnAligned := tail.linkEven
    codeExtent := text.ram.noWrap
    resultExtent := result.symm ▸ outArea.ram.noWrap
    inputExtent := source.symm ▸ inArea.ram.noWrap
    separateInput := ?_
    separateCode := ?_
    executable := text.exec
    writable := fun p h => (areaAccess outArea p (result ▸ h)).2
    inputReadable := fun p h => (areaAccess inArea p (source ▸ h)).1 }
  · change (fieldRegion (freezeOutput u)).base.toNat % 8 = 0
    rw [result]
    exact outArea.aligned
  · change (fieldRegion (freezeInput u)).base.toNat % 8 = 0
    rw [source]
    exact inArea.aligned
  · rw [result, source]
    exact disjointSlices c.stack.ram.noWrap outSpan inSpan (by decide) (by decide) (by cases x <;> decide)
  · intro p h
    have inStack := slice_inside c.stack.ram.noWrap outSpan (by decide) p (result ▸ h.1)
    exact c.stackShared p inStack (.inr (.inr (.inr (.inl h.2))))

end Crypto.Ed25519.PointEncode.RISCV64
