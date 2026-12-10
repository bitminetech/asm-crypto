import Proofs.BlsFpSqrt.X86StandardSquareGeometry
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 18000
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (Event read64_write64)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
def squareAuthority {base : Val} (c : Invocation false base) (s : Cpu) : Authority :=
  Crypto.BlsFpPow.X86_64.Standard.StandardCall.childAuthority (multiplyAt false base) (squareEntry false base s) c.authority

theorem square_child_exclusive {base : Val} {c : Invocation false base} {s : Cpu} (p : Powered c s)
    (x : Val) (member : (Crypto.BlsFpMul.X86_64.StandardCall.callScope (multiplyAt false base) (squareEntry false base s)).exclusive x) :
    (frame c.cpu).Contains x := by
  rcases member with output | scratch
  · rw [square_result_region p] at output
    exact regionSlice_inside _ _ _ c.frame_valid (by change 992 + 48 ≤ 1096; decide) _ output
  · rw [square_scratch p] at scratch
    exact regionSlice_inside _ _ _ c.frame_valid (by change 880 + 56 ≤ 1096; decide) _ scratch

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
def squareInvocation {base : Val} {c : Invocation false base} {s : Cpu} (p : Powered c s)
    (code : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base s)) :
    Crypto.BlsFpMul.X86_64.StandardCall.Invocation (multiplyAt false base) := by
  let mid := squareEntry false base s
  let auth := squareAuthority c s
  let h := square_entry p
  have savedRead (x : Val) (inside : (Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion mid).Contains x) :
      canonical x = true ∧ auth.readable x := by
    have cap := c.stackRead x (square_child_exclusive p x (.inr inside))
    exact ⟨cap.1, Crypto.BlsFpPow.X86_64.Standard.StandardCall.child_authority_scratch_read inside cap.2⟩
  have inputValid := regionSlice_valid _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide)
  have inputRead (x : Val) (held : (candidateArea c.cpu).Contains x) :=
    c.stackRead x (regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) _ held)
  have prodApart : (frame c.cpu).Disjoint (poolArea false base) := by
    intro x h
    exact c.exclusiveShared x (.inl h.1) (.inr (.inr (.inr (.inl h.2))))
  have inputAlign : (candidateArea c.cpu).base.toNat % 8 = 0 := by
    have fits := c.stackAvailable
    have sp := c.stackAligned
    rw [candidate_address, BitVec.toNat_sub]
    change ((2 ^ 64 - 152 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64) % 8 = 0
    omega
  have squareAlign : (squareArea c.cpu).base.toNat % 8 = 0 := by
    rw [square_address, ← candidate_address, BitVec.toNat_add]
    change (((candidateArea c.cpu).base.toNat + 48) % 2 ^ 64) % 8 = 0
    omega
  have unchanged (x : Val) (held : (poolArea false base).Contains x) : mid.mem.read x = c.cpu.mem.read x :=
    (square_entry_unchanged p x (fun yes => prodApart x ⟨inner_in_frame c yes, held⟩)).trans
      (p.unchanged x (fun yes => prodApart x ⟨yes, held⟩))
  refine {
    cpu := mid
    authority := auth
    pc := h.pc
    live := h.live
    code := code
    stackAligned := ?_
    leftAligned := square_left p ▸ inputAlign
    rightAligned := square_right p ▸ inputAlign
    resultAligned := square_result_region p ▸ squareAlign
    poolAligned := (standard_pool base).symm ▸ c.poolAligned
    codeExtent := c.codeValid .multiply
    codeAccess := ?_
    executableReadOnly := fun x allowed denied => (c.codeRights .multiply).separate x allowed.1 denied.1
    left := ?_
    right := ?_
    pool := ?_
    stackExtent := ?_
    stackResult := ?_
    scratch := ⟨?_, savedRead⟩
    scratchWrite := ?_
    scratchLeft := ?_
    scratchRight := ?_
    scratchPool := ?_
    link := ?_
    resultExtent := ?_
    resultWrite := ?_
    permissions := Crypto.BlsFpPow.X86_64.Standard.StandardCall.child_authority_scoped _ _ _
    returnCanonical := square_return p ▸ c.canonicalAfterMul
    modulusImage := ?_
    inverseImage := ?_
    leftAlias := ?_
    rightAlias := ?_
    rightBound := ?_ }
  · rw [h.stack, BitVec.toNat_sub]
    have fits := c.stackAvailable
    have sp := c.stackAligned
    change ((2 ^ 64 - 160 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64) % 16 = 8
    omega
  · intro x held
    let j := (x - multiplyAt false base).toNat
    have reconstruction := Crypto.ARM64.Imported.address_reconstruct (multiplyAt false base) x
    have fits : j < Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.x86Instructions := by
      have lower : (multiplyAt false base).toNat ≤ x.toNat := held.1
      have upper : x.toNat < (multiplyAt false base).toNat + Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.x86Instructions := held.2
      change (x - multiplyAt false base).toNat < _
      rw [BitVec.toNat_sub]
      have bound := x.isLt
      have eq : (2 ^ 64 - (multiplyAt false base).toNat + x.toNat) % 2 ^ 64 = x.toNat - (multiplyAt false base).toNat := by omega
      rw [eq]
      omega
    have grant := (c.codeRights .multiply).code j fits
    change canonical (multiplyAt false base + BitVec.ofNat 64 j) = true ∧
      c.authority.executable (multiplyAt false base + BitVec.ofNat 64 j) at grant
    rw [show multiplyAt false base + BitVec.ofNat 64 j = x from reconstruction] at grant
    exact ⟨grant.1, Crypto.BlsFpPow.X86_64.Standard.StandardCall.child_authority_code held grant.2⟩
  · refine ⟨square_left p ▸ inputValid, ?_⟩
    intro x h
    have grant := inputRead x (square_left p ▸ h)
    exact ⟨grant.1, Crypto.BlsFpPow.X86_64.Standard.StandardCall.child_authority_left h grant.2⟩
  · refine ⟨square_right p ▸ inputValid, ?_⟩
    intro x h
    have grant := inputRead x (square_right p ▸ h)
    exact ⟨grant.1, Crypto.BlsFpPow.X86_64.Standard.StandardCall.child_authority_right h grant.2⟩
  · refine ⟨(standard_pool base).symm ▸ c.constants.extent, ?_⟩
    intro x h
    have grant := c.constants.read x (standard_pool base ▸ h)
    exact ⟨grant.1, Crypto.BlsFpPow.X86_64.Standard.StandardCall.child_authority_pool h grant.2⟩
  · rw [square_frame p]
    exact regionSlice_valid _ _ _ c.frame_valid (by change 880 + 64 ≤ 1096; decide)
  · rw [square_frame p, square_result_region p]
    exact regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 992 + 48 ≤ 1096; decide)
  · rw [square_scratch p]
    exact regionSlice_valid _ _ _ c.frame_valid (by change 880 + 56 ≤ 1096; decide)
  · intro x inside
    have grant := c.stackWrite x (square_child_exclusive p x (.inr inside))
    exact ⟨grant.1, Crypto.BlsFpPow.X86_64.Standard.StandardCall.child_authority_scratch_write inside grant.2⟩
  · rw [square_scratch p, square_left p]
    exact regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 944 + 48 ≤ 1096; decide)
  · rw [square_scratch p, square_right p]
    exact regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 944 + 48 ≤ 1096; decide)
  · intro x h
    exact prodApart x ⟨square_child_exclusive p x (.inr h.1), standard_pool base ▸ h.2⟩
  · refine ⟨square_slot p ▸ inner_valid c, ?_⟩
    intro x inside
    have grant := c.stackRead x (inner_in_frame c (square_slot p ▸ inside))
    exact ⟨grant.1, Crypto.BlsFpPow.X86_64.Standard.StandardCall.child_authority_link inside grant.2⟩
  · rw [square_result_region p]
    exact regionSlice_valid _ _ _ c.frame_valid (by change 992 + 48 ≤ 1096; decide)
  · intro x inside
    have grant := c.stackWrite x (square_child_exclusive p x (.inl inside))
    exact ⟨grant.1, Crypto.BlsFpPow.X86_64.Standard.StandardCall.child_authority_output inside grant.2⟩
  · rw [standard_modulus_limbs, standard_pool, limbs_kept _ _ _ c.constants.extent (by change 48 ≤ 56; decide) unchanged]
    have old := c.poolMatch
    simp only [Bool.false_eq_true, if_false] at old
    rw [standard_modulus_limbs, standard_pool] at old
    exact old
  · rw [standard_inverse_address, standard_pool,
      read_word_of_agreement _ _ _ c.constants.extent unchanged 48 (by change 48 + 8 ≤ 56; decide)]
    have old := c.inverseMatch
    simp only [Bool.false_eq_true, if_false] at old
    rw [standard_inverse_address, standard_pool] at old
    exact old
  · rw [square_result_region p, square_left p]
    exact (fun x h => regionSlices_disjoint (frame c.cpu) 944 48 992 48 c.frame_valid
      (by decide) (by change 992 + 48 ≤ 1096; decide) x ⟨h.2, h.1⟩)
  · rw [square_result_region p, square_right p]
    exact (fun x h => regionSlices_disjoint (frame c.cpu) 944 48 992 48 c.frame_valid
      (by decide) (by change 992 + 48 ≤ 1096; decide) x ⟨h.2, h.1⟩)
  · rw [square_right p]
    have keeps := limbs_kept s.mem mid.mem (candidateArea c.cpu) inputValid (by change 48 ≤ 48; decide)
      (fun x within => square_entry_unchanged p x (fun hit =>
        regionSlices_disjoint (frame c.cpu) 936 8 944 48 c.frame_valid
          (by decide) (by change 944 + 48 ≤ 1096; decide) x ⟨hit, within⟩))
    change (readLimbs mid.mem (candidateArea c.cpu).base).value < _
    rw [keeps, p.value]
    exact Crypto.BlsFpSqrt.fromFp_canonical _

end Crypto.BlsFpSqrt.X86_64.Standard
