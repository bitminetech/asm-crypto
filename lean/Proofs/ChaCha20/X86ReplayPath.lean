import Proofs.ChaCha20.X86LinkedScheduling

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte ObservedByte)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (CodeLoaded byteLength)

def permittedEvent (authority : Authority) (event : Crypto.X86_64.Event) : Prop :=
  (∀ p, DataByte ⟨false, event.1, event.2.1.len⟩ p → canonical p = true ∧ authority.executable p) ∧
  (∀ a ∈ event.2.2, ∀ p, DataByte a p → canonical p = true ∧
    if a.write then authority.writable p else authority.readable p)

private theorem decoded_lookup {code : Option (List (Nat × Instr))} {off : Nat} {i : Instr}
    (decoded : Crypto.Keccak256.instructionAt code off = some i) :
    ∃ sites, code = some sites ∧ (off, i) ∈ sites := by
  unfold Crypto.Keccak256.instructionAt at decoded
  obtain ⟨sites, scanned, selection⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨site, found, exactOp⟩ := Option.bind_eq_some_iff.mp selection
  have item : site = (off, i) := Prod.ext (by simpa using List.find?_some found) (Option.some.inj exactOp)
  exact ⟨sites, scanned, item ▸ List.mem_of_find?_eq_some found⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem count_and_forms :
    byteLength blockInstructions = blockSize ∧ byteLength xorInstructions = xorSize ∧
      (blockCode.map (fun sites => sites.all fun site => blockForm site.2.op)).getD false = true := by
  decide +kernel

theorem linked_known {off : Nat} {i : Instr} (decoded : linkedDecode off = some i) :
    (∃ forms, accessForms i = some forms) ∧ (blockForm i.op = true ∨ (wrapperOp i).isSome = true) := by
  unfold linkedDecode at decoded
  cases block : decodeAt off with
  | some op =>
    rw [block] at decoded
    change some op = some i at decoded
    cases decoded
    obtain ⟨sites, scanned, member⟩ := decoded_lookup block
    have access := operands_classified.1
    have known := count_and_forms.2.2
    rw [scanned] at access known
    exact ⟨Option.isSome_iff_exists.mp (List.all_eq_true.mp access _ member),
      .inl (List.all_eq_true.mp known _ member)⟩
  | none =>
    rw [block] at decoded
    change (if xorOffset ≤ off then Crypto.Keccak256.instructionAt xorCode (off - xorOffset) else none) =
      some i at decoded
    split at decoded
    next =>
      obtain ⟨sites, scanned, member⟩ := decoded_lookup decoded
      have access := operands_classified.2
      rw [scanned] at access
      exact ⟨Option.isSome_iff_exists.mp (List.all_eq_true.mp access _ member), .inr (decoded_wrapper_form decoded)⟩
    next => contradiction

def linkedImageByte (base p : Val) : Prop :=
  (∃ j < blockSize, p = atByte base j) ∨ (∃ j < xorSize, p = atByte (atByte base xorOffset) j)

private theorem loaded_after_step {base : Val} {s : Cpu} {i : Instr}
    (loaded : LinkedImage base s) (same : ∀ p, linkedImageByte base p → (X86.step i s).mem.read p = s.mem.read p) :
      LinkedImage base (X86.step i s) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    have inside : j < blockSize := by rwa [← count_and_forms.1]
    exact (congrArg UInt8.ofBitVec (same _ (.inl ⟨j, inside, rfl⟩))).trans (loaded.block j hj)
  · intro j hj
    have inside : j < xorSize := by rwa [← count_and_forms.2.1]
    exact (congrArg UInt8.ofBitVec (same _ (.inr ⟨j, inside, rfl⟩))).trans (loaded.wrapper j hj)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
theorem LinkedPath.replay {base : Val} {s out : Cpu} {code : List Instr} {authority : Authority}
    (path : LinkedPath base s code out) (image : LinkedImage base s) (complete : out.ms = none)
    (allowed : ∀ e ∈ observations code s, permittedEvent authority e)
    (readOnly : ∀ p, linkedImageByte base p → ¬ authority.writable p) :
    LinkedReplay base authority s code (observations code s) out := by
  induction path with
  | nil => exact .nil _
  | @step s out off i tail pc fits decoded later ih =>
    have last : (execute tail (X86.step i s)).ms = none := by rw [later.executes]; exact complete
    have next := Crypto.Keccak256.X86_64.run_live_before tail (X86.step i s) last
    have live := Crypto.Keccak256.X86_64.step_live_before i s next
    obtain ⟨⟨operands, decodedOperands⟩, form⟩ := linked_known decoded
    let accesses := operands.map (Crypto.X86_64.AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len))
    have observe : accessed i s = some accesses := by simp only [accessed, decodedOperands, Option.map_some]; rfl
    have events : observations (i :: tail) s = (s.rip, i, accesses) :: observations tail (X86.step i s) := by
      simp only [observations, observe, Option.getD_some]
    rw [events] at allowed ⊢
    have permit : PermittedAccesses authority s i accesses := allowed _ List.mem_cons_self
    have stable (p : Val) (read : linkedImageByte base p) (a : Crypto.ARM64.Imported.DataAccess)
        (seen : a ∈ accesses) (write : a.write = true) : ¬DataByte a p := by
      intro hit
      exact readOnly p read (by simpa only [write, if_true] using (permit.2 a seen p hit).2)
    have kept := loaded_after_step image (fun p read => by
      rcases form with v | scalar
      · exact block_memory_outside i s v live accesses observe p (stable p read)
      · obtain ⟨effect, touches, write, _⟩ :=
          wrapper_memory_effect i s s.mem accesses scalar live observe (fun _ _ => rfl)
        rw [write]
        exact effect.frame _ _ (fun h => by
          obtain ⟨a, seen, write, hit⟩ := touches p h
          exact stable p read a seen write hit))
    have expected : linkedDecode (s.rip - base).toNat = some i := by
      rwa [pc, atByte, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    exact .step live expected (fetch_linked image pc fits decoded) form observe permit
      (ih kept complete (fun event member => allowed event (List.mem_cons_of_mem _ member)))


private theorem xor_decoded_extent {off : Nat} {i : Instr}
    (decoded : Crypto.Keccak256.instructionAt xorCode off = some i) : off + i.len ≤ xorSize := by
  obtain ⟨sites, scanned, present⟩ := decoded_lookup decoded
  obtain ⟨shape⟩ := Crypto.Keccak256.decodedBytes scanned present
  have total := congrArg byteLength shape.partition
  have partition : byteLength xorInstructions =
      byteLength shape.before + shape.bytes.size + byteLength shape.after := by
    simpa only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList,
      Nat.add_assoc] using total
  have offset := shape.address
  have width := shape.size
  rw [count_and_forms.2.1] at partition
  omega

private theorem linked_fetch_byte {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (pc : s.rip = atByte base off) (decoded : linkedDecode off = some i) {p : Val}
    (covered : DataByte ⟨false, s.rip, i.len⟩ p) : linkedImageByte base p := by
  obtain ⟨j, width, rfl⟩ := covered
  change j < i.len at width
  unfold linkedDecode at decoded
  cases block : decodeAt off with
  | some op =>
    rw [block] at decoded
    change some op = some i at decoded
    cases decoded
    have span := block_decoded_extent block
    apply Or.inl
    refine ⟨off + j, by omega, ?_⟩
    change atByte s.rip j = _
    rw [pc, atByte_add]
  | none =>
    rw [block] at decoded
    change (if xorOffset ≤ off then Crypto.Keccak256.instructionAt xorCode (off - xorOffset) else none) =
      some i at decoded
    split at decoded
    next inside =>
      have span := xor_decoded_extent decoded
      apply Or.inr
      refine ⟨off - xorOffset + j, by omega, ?_⟩
      change atByte s.rip j = _
      rw [pc, atByte_add, atByte_add]
      exact congrArg (atByte base) (by omega)
    next => contradiction

theorem LinkedPath.fetch_grants {base : Val} {s t : Cpu} {code : List Instr} {authority : Authority}
    (path : LinkedPath base s code t)
    (image : ∀ p, linkedImageByte base p → canonical p = true ∧ authority.executable p) :
    ∀ e ∈ observations code s, ∀ p, DataByte ⟨false, e.1, e.2.1.len⟩ p →
      canonical p = true ∧ authority.executable p := by
  induction path with
  | nil => simp [observations]
  | step pc _ decoded _ ih =>
    intro e member p covered
    simp only [observations, List.mem_cons] at member
    rcases member with rfl | rest
    · exact image p (linked_fetch_byte pc decoded covered)
    · exact ih e rest p covered

end Crypto.ChaCha20.X86_64
