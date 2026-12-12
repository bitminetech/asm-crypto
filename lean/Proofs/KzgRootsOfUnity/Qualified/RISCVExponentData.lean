import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64

private theorem load_grants (slots : List (Reg × Nat)) (s : CPU)
    (disjoint : ∀ slot ∈ slots, slot.1 ≠ 7#5)
    (canRead : ∀ slot ∈ slots, (Access.read (s.reg 7#5 + BitVec.ofNat 64 slot.2) .double).permitted s.mem = true) :
    DataGrants (slots.map (fun slot => scalar (.load .double slot.1 7 (BitVec.ofNat 64 slot.2)) 4)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot rest ih =>
    let op := scalar (.load .double slot.1 7 (BitVec.ofNat 64 slot.2)) 4
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧ DataGrants _ (op.step s)
    refine ⟨?_, ih _ (fun i h => disjoint i (List.mem_cons_of_mem _ h)) ?_⟩
    · change (Access.read (s.reg 7#5 + BitVec.ofNat 64 slot.2) .double).permitted s.mem && true = true
      simpa using canRead slot List.mem_cons_self
    · have stable : (op.step s).reg 7#5 = s.reg 7#5 := by
        change ((s.advance 4).put slot.1 _).reg 7#5 = _
        rw [reg_put, if_neg (Ne.symm (disjoint slot List.mem_cons_self))]
        rfl
      have memory : (op.step s).mem = s.mem := rfl
      intro i hit
      rw [stable, memory]
      exact canRead i (List.mem_cons_of_mem _ hit)

set_option maxHeartbeats 1500000 in
theorem exponent_load_grants (s : CPU)
    (canRead : ∀ i : Fin 4, (Access.read (s.reg 7#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true) :
    DataGrants (exponentLoads.drop 4) s := by
  let words : List (Reg × Nat) := [(12,0), (13,8), (14,16), (15,24)]
  change DataGrants (words.map (fun slot => scalar (.load .double slot.1 7 (BitVec.ofNat 64 slot.2)) 4)) s
  apply load_grants _ _ (by decide +kernel)
  intro slot hit
  simp [words] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact canRead 0
  · exact canRead 1
  · exact canRead 2
  · exact canRead 3

private theorem store_grants (slots : List (Reg × Nat)) (s : CPU)
    (canWrite : ∀ slot ∈ slots, (Access.write (s.reg 2#5 + BitVec.ofNat 64 slot.2) .double).permitted s.mem = true) :
    DataGrants (slots.map (fun slot => scalar (.store .double slot.1 2 (BitVec.ofNat 64 slot.2)) 2)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot rest ih =>
    let op := scalar (.store .double slot.1 2 (BitVec.ofNat 64 slot.2)) 2
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧ DataGrants _ (op.step s)
    refine ⟨?_, ih _ ?_⟩
    · change (Access.write (s.reg 2#5 + BitVec.ofNat 64 slot.2) .double).permitted s.mem && true = true
      simpa using canWrite slot List.mem_cons_self
    · intro i hit
      have stable : (op.step s).reg 2#5 = s.reg 2#5 := rfl
      rw [stable]
      let addr := s.reg 2#5 + BitVec.ofNat 64 i.2
      have eq := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s)
        (fun p => p.w && !p.x) addr 8
      unfold Access.permitted Arm64.Memory.canWrite
      change ((addr.toNat % 8 == 0) && (op.step s).mem.allPerm (fun p => p.w && !p.x) addr 8) = true
      rw [eq]
      exact canWrite i (List.mem_cons_of_mem _ hit)

set_option maxHeartbeats 1500000 in
theorem exponent_store_grants (s : CPU)
    (canWrite : ∀ i : Fin 4, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true) :
    DataGrants exponentStores s := by
  let words : List (Reg × Nat) := [(12,0), (13,8), (14,16), (15,24)]
  change DataGrants (words.map (fun slot => scalar (.store .double slot.1 2 (BitVec.ofNat 64 slot.2)) 2)) s
  apply store_grants
  intro slot hit
  simp [words] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact canWrite 0
  · exact canWrite 1
  · exact canWrite 2
  · exact canWrite 3

theorem exponent_fragments :
    checkFragment .roots 0x32 (exponentLoads.take 4) = true ∧
    checkFragment .roots 0x42 (exponentLoads.drop 4) = true ∧
    checkFragment .roots 0x52 exponentShift = true ∧
    checkFragment .roots 0x7a exponentStores = true ∧
    checkFragment .roots 0x82 (prepareGenerator ++ [nearCall riscvFromU64Delta riscvFromU64Call]) = true := by
  decide +kernel

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
