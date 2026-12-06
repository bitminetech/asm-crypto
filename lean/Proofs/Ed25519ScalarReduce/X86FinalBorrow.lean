import Proofs.Ed25519ScalarReduce.X86FinalGeometry

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModMul.X86_64 (readLimbs)

private theorem final_return {base : Val} (call : Invocation base) (args : FinalArguments base call.cpu) :
    canonical ((finalEntry base call.cpu).mem.readSize .q ((finalEntry base call.cpu).regs.get .rsp)) = true := by
  have resumed := Site.standardProduct.resume_word base (beforeFinal base call.cpu)
  have addr : (beforeFinal base call.cpu).rip + 5#64 = base + BitVec.ofNat 64 215 := by
    rw [args.cursor]
    change base + 210#64 + 5#64 = base + 215#64
    bv_omega
  exact (congrArg canonical (resumed.trans addr)).trans
    ((call.code_rights .entry).code 215 (by change 215 < byteLength image; decide +kernel)).1

def Invocation.final_child {base : Val} (call : Invocation base) (args : FinalArguments base call.cpu)
    {events} (path : LinkedRun base call.authority call.cpu events (finalEntry base call.cpu))
    (rightBound :
      (readLimbs (finalEntry base call.cpu).mem (ScalarMul.X86_64.rightRegion (finalEntry base call.cpu)).base).value <
      (readLimbs (finalEntry base call.cpu).mem (poolRegion base).base).value) :
    ScalarMul.X86_64.Invocation (Text.multiply.address base) := by
  let s := finalEntry base call.cpu
  let dest := Text.multiply.address base
  let scope := ScalarMul.X86_64.callScope dest s
  have geom : FinalGeometry base call.cpu s := call.final_geometry args
  have aligned := call.final_alignment args
  have within (off len : Nat) (fits : off + len ≤ 240) (p : Val)
      (inside : (regionSlice (scratchRegion call.cpu) off len).Contains p) : (scratchRegion call.cpu).Contains p :=
    regionSlice_inside _ _ _ call.scratch.extent fits p inside
  have sliceValid (off len : Nat) (fits : off + len ≤ 240) :
      (regionSlice (scratchRegion call.cpu) off len).Valid :=
    regionSlice_valid _ _ _ call.scratch.extent fits
  have readable {r : Region} {off len : Nat} (layout : r = regionSlice (scratchRegion call.cpu) off len)
      (fits : off + len ≤ 240) (protect : ∀ p, r.Contains p → scope.protected p) :
      ScalarMul.X86_64.Readable r (childAuthority call.authority scope) := by
    constructor
    · exact layout ▸ sliceValid off len fits
    · intro p hit
      obtain ⟨canon, allow⟩ := call.scratch.read p (within off len fits p (layout ▸ hit))
      exact ⟨canon, allow, protect p hit⟩
  refine { cpu := s
           authority := childAuthority call.authority scope
           pc := rfl
           live := ((Site.standardProduct.call_state base (beforeFinal base call.cpu)).2.2.2.2.trans args.live)
           code := path.keeps_code (call.code_rights .multiply) (call.code .multiply)
           stackAligned := aligned.1
           leftAligned := aligned.2.1
           rightAligned := aligned.2.2.1
           resultAligned := aligned.2.2.2.1
           tableAligned := aligned.2.2.2.2
           codeExtent := call.codeValid .multiply
           codeAccess := ?_
           executableReadOnly := fun p h w => call.codeReadOnly p h.1 w.1
           left := readable geom.left (by decide) (fun _ hit => .inl (.inr (.inr (.inl hit))))
           right := readable geom.right (by decide) (fun _ hit => .inl (.inr (.inr (.inr (.inl hit)))))
           table := ?_
           stackExtent := geom.stack ▸ sliceValid 0 56 (by decide)
           stackResult := ?_
           scratch := readable geom.scratch (by decide) (fun _ hit => .inr (.inr hit))
           scratchWrite := ?_
           scratchLeft := ?_
           scratchRight := ?_
           scratchTable := ?_
           link := readable geom.link (by decide) (fun _ hit => .inl (.inr (.inl hit)))
           resultLeft := ?_
           resultRight := ?_
           resultTable := ?_
           resultExtent := geom.result ▸ call.outputValid
           resultWrite := ?_
           permissions := child_scoped _ _
           returnCanonical := final_return call args
           modulus := ?_
           rightBound := ?_ }
  · intro p hit
    obtain ⟨canon, allow⟩ := call.codeAccess .multiply p hit
    exact ⟨canon, allow, .inl (.inl hit)⟩
  · refine ⟨geom.table ▸ call.pool.extent, ?_⟩
    intro p hit
    obtain ⟨canon, allow⟩ := call.pool.read p (geom.table ▸ hit)
    exact ⟨canon, allow, .inl (.inr (.inr (.inr (.inr hit))))⟩
  · rw [geom.stack, geom.result]
    exact disjoint_subsets call.scratchOutput (within 0 56 (by decide)) (fun _ h => h)
  · intro p hit
    obtain ⟨canon, allow⟩ := call.scratchWrite p (within 0 48 (by decide) p (geom.scratch ▸ hit))
    exact ⟨canon, allow, .inr hit⟩
  · rw [geom.scratch, geom.left]
    exact regionSlices_disjoint _ 0 48 56 32 call.scratch.extent (by decide) (by change _ ≤ 240; decide)
  · rw [geom.scratch, geom.right]
    exact regionSlices_disjoint _ 0 48 88 32 call.scratch.extent (by decide) (by change _ ≤ 240; decide)
  · rw [geom.scratch, geom.table]
    exact disjoint_subsets call.scratchPool (within 0 48 (by decide)) (fun _ h => h)
  · rw [geom.result, geom.left]
    exact fun p hits => call.scratchOutput p ⟨within 56 32 (by decide) p hits.2, hits.1⟩
  · rw [geom.result, geom.right]
    exact fun p hits => call.scratchOutput p ⟨within 88 32 (by decide) p hits.2, hits.1⟩
  · rw [geom.result, geom.table]
    exact call.outputPool
  · intro p hit
    obtain ⟨canon, allow⟩ := call.outputWrite p (geom.result ▸ hit)
    exact ⟨canon, allow, .inl hit⟩
  · rw [geom.table]
    exact call.modulus_after path
  · rw [geom.table]
    exact rightBound

end Crypto.Ed25519.ScalarReduce.X86_64
