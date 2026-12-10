import Proofs.Ed25519ScalarReduce.X86SumGeometry

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Keccak256 (byteLength)

local notation "AddInvoke" => Crypto.Ed25519.ScalarAdd.X86_64.Invocation
local notation "AddScope" => Crypto.Ed25519.ScalarAdd.X86_64.scopeAt
local notation "AddReadable" => Crypto.Ed25519.ScalarAdd.X86_64.Readable

private theorem Invocation.sum_link {base : Val} (call : Invocation base) (args : SumArguments base call.cpu) :
    canonical ((sumEntry base call.cpu).mem.readSize .q ((sumEntry base call.cpu).regs.get .rsp)) = true := by
  have word := Site.sum.resume_word base (beforeSum base call.cpu)
  have address : (beforeSum base call.cpu).rip + 5#64 = base + BitVec.ofNat 64 160 := by
    rw [args.cursor]
    change base + 155#64 + 5#64 = base + 160#64
    bv_omega
  exact (congrArg canonical (word.trans address)).trans
    ((call.code_rights .entry).code 160 (by change 160 < byteLength image; decide +kernel)).1

private theorem subregion_read {r parent : Region} {authority : Authority} {scope : BorrowScope}
    (valid : r.Valid) (initial : ScalarMul.X86_64.Readable parent authority)
    (inside : ∀ p, r.Contains p → parent.Contains p) (held : ∀ p, r.Contains p → scope.protected p) :
    AddReadable r (childAuthority authority scope) := by
  refine ⟨valid, ?_⟩
  intro p here
  obtain ⟨canon, ok⟩ := initial.read p (inside p here)
  exact ⟨canon, ok, held p here⟩

def Invocation.sum_child {base : Val} (call : Invocation base) (args : SumArguments base call.cpu)
    {events} (path : LinkedRun base call.authority call.cpu events (sumEntry base call.cpu))
    (boundLeft : (readLimbs (sumEntry base call.cpu).mem ((snapshotRegion call.cpu).base + 64#64)).value <
      (readLimbs (sumEntry base call.cpu).mem (poolRegion base).base).value)
    (boundRight : (readLimbs (sumEntry base call.cpu).mem ((snapshotRegion call.cpu).base + 96#64)).value <
      (readLimbs (sumEntry base call.cpu).mem (poolRegion base).base).value) :
    AddInvoke Text.addition.bytes 136 (Text.addition.address base) := by
  let s := sumEntry base call.cpu
  let scope := AddScope Text.addition.bytes 136 (Text.addition.address base) s
  have geom := call.sum_geometry args
  have alignment := call.sum_alignment args
  let inside off len (fits : off + len ≤ 240) := regionSlice_inside (scratchRegion call.cpu) off len call.scratch.extent fits
  have slotValid : (Crypto.Ed25519.ScalarAdd.X86_64.resultRegion s).Valid := by
    rw [geom.result]
    exact regionSlice_valid _ _ _ call.scratch.extent (by change 88 ≤ 240; decide)
  have resultInside (p : Val) (h : (Crypto.Ed25519.ScalarAdd.X86_64.resultRegion s).Contains p) :
      (scratchRegion call.cpu).Contains p := by
    rw [geom.result] at h
    exact inside 56 32 (by decide) p h
  have step := Site.sum.call_state base (beforeSum base call.cpu)
  refine { cpu := s
           authority := childAuthority call.authority scope
           pc := rfl
           image := path.keeps_code (call.code_rights .addition) (call.code .addition)
           live := step.2.2.2.2.trans args.live
           stackAligned := alignment.1
           leftAligned := alignment.2.1
           rightAligned := alignment.2.2.1
           modulusAligned := alignment.2.2.2.1
           resultAligned := alignment.2.2.2.2
           codeExtent := call.codeValid .addition
           resultExtent := slotValid
           resultLeft := ?_
           resultRight := ?_
           resultCode := disjoint_subsets (call.scratchCode .addition) resultInside (fun _ h => h)
           resultModulus := ?_
           resultLink := ?_
           modulusLength := by decide
           left := ?_
           right := ?_
           modulus := ?_
           link := ?_
           outputRead := ?_
           outputWrite := ?_
           codeAccess := ?_
           exeReadOnly := fun p h w => call.codeReadOnly p h.1 w.1
           returnCanonical := call.sum_link args
           permissions := child_scoped _ _
           leftBound := ?_
           rightBound := ?_ }
  · rw [geom.result, geom.left]
    exact regionSlices_disjoint _ 56 32 120 32 call.scratch.extent (by decide) (by change 152 ≤ 240; decide)
  · rw [geom.result, geom.right]
    exact regionSlices_disjoint _ 56 32 152 32 call.scratch.extent (by decide) (by change 184 ≤ 240; decide)
  · rw [geom.table]
    exact disjoint_subsets call.scratchPool resultInside (fun _ h => h)
  · rw [geom.result, geom.link]
    exact fun p hit => regionSlices_disjoint _ 48 8 56 32 call.scratch.extent (by decide) (by change 88 ≤ 240; decide) p ⟨hit.2, hit.1⟩
  · refine subregion_read ?_ call.scratch ?_ (fun _ hit => .inl (.inr (.inr (.inl hit))))
    · rw [geom.left]; exact regionSlice_valid _ 120 32 call.scratch.extent (by change 152 ≤ 240; decide)
    · rw [geom.left]; exact inside 120 32 (by decide)
  · refine subregion_read ?_ call.scratch ?_ (fun _ hit => .inl (.inr (.inr (.inr (.inl hit)))))
    · rw [geom.right]; exact regionSlice_valid _ 152 32 call.scratch.extent (by change 184 ≤ 240; decide)
    · rw [geom.right]; exact inside 152 32 (by decide)
  · refine subregion_read (geom.table ▸ call.pool.extent) call.pool ?_ (fun _ hit => .inl (.inr (.inr (.inr (.inr hit)))))
    rw [geom.table]
    exact fun _ h => h
  · refine subregion_read ?_ call.scratch ?_ (fun _ hit => .inl (.inr (.inl hit)))
    · rw [geom.link]; exact regionSlice_valid _ 48 8 call.scratch.extent (by change 56 ≤ 240; decide)
    · rw [geom.link]; exact inside 48 8 (by decide)
  · intro p hit
    obtain ⟨canon, read⟩ := call.scratch.read p (resultInside p hit)
    exact ⟨canon, read, .inr hit⟩
  · intro p hit
    obtain ⟨canon, write⟩ := call.scratchWrite p (resultInside p hit)
    exact ⟨canon, write, hit⟩
  · intro p hit
    obtain ⟨canon, execute⟩ := call.codeAccess .addition p hit
    exact ⟨canon, execute, .inl (.inl hit)⟩
  · rw [step.2.1 .rdi (by decide), step.2.1 .rdx (by decide), args.left, args.table]
    exact boundLeft
  · rw [step.2.1 .rsi (by decide), step.2.1 .rdx (by decide), args.right, args.table]
    exact boundRight

end Crypto.Ed25519.ScalarReduce.X86_64
