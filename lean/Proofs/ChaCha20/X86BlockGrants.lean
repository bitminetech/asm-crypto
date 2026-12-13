import Proofs.ChaCha20.X86Access
import Proofs.HMACSHA256.X86Program

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (AccessForm DataByte)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

private def ordinaryAddress (a : AccessForm) : Bool :=
  decide (a.ea.index = none ∧ a.ea.seg = none)

private def blockAccessFits (off len : Nat) (a : AccessForm) : Bool :=
  ordinaryAddress a && match a.ea.ripRel, a.ea.base with
  | true, none => !a.write && decide (off + len + a.ea.disp.toNat = 0x480 ∧ a.bytes ≤ 16)
  | false, some .rdi => !a.write && decide (a.ea.disp.toNat + a.bytes ≤ 32)
  | false, some .rsi => !a.write && decide (a.ea.disp.toNat + a.bytes ≤ 4)
  | false, some .rdx => !a.write && decide (a.ea.disp.toNat + a.bytes ≤ 12)
  | false, some .rcx => a.write && decide (a.ea.disp.toNat + a.bytes ≤ 64)
  | false, some .rsp => !a.write && decide (a.ea.disp.toNat + a.bytes ≤ 8)
  | _, _ => false

private def blockSiteFits (site : Nat × Instr) : Bool :=
  decide (site.1 + site.2.len ≤ blockSize) &&
  ((accessForms site.2).map (fun accesses => accesses.all (blockAccessFits site.1 site.2.len))).getD false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem linked_block_grants : (blockCode.map (List.all · blockSiteFits)).getD false = true := by
  decide +kernel

theorem block_decoded_extent {off : Nat} {i : Instr} (decoded : decodeAt off = some i) :
    off + i.len ≤ blockSize := by
  unfold decodeAt Crypto.Keccak256.instructionAt at decoded
  obtain ⟨sites, code, picked⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨site, found, resolved⟩ := Option.bind_eq_some_iff.mp picked
  have actual : site = (off, i) := Prod.ext (by simpa using List.find?_some found) (Option.some.inj resolved)
  have verified := linked_block_grants
  rw [code] at verified
  have policy := List.all_eq_true.mp verified site (List.mem_of_find?_eq_some found)
  rw [actual] at policy
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp policy).1

structure BlockAuthority (base : Val) (s : Cpu) (authority : Authority) : Prop where
  code : ∀ i < blockSize, canonical (atByte base i) = true ∧ authority.executable (atByte base i)
  key : ∀ i < 32, canonical (atByte (keyAddress s) i) = true ∧ authority.readable (atByte (keyAddress s) i)
  counter : ∀ i < 4, canonical (atByte (counterAddress s) i) = true ∧ authority.readable (atByte (counterAddress s) i)
  nonce : ∀ i < 12, canonical (atByte (nonceAddress s) i) = true ∧ authority.readable (atByte (nonceAddress s) i)
  output : ∀ i < 64, canonical (atByte (outputAddress s) i) = true ∧ authority.writable (atByte (outputAddress s) i)
  literal : ∀ i < 16, canonical (atByte (base + 0x480#64) i) = true ∧ authority.readable (atByte (base + 0x480#64) i)
  link : ∀ i < 8, canonical (atByte (s.regs.get .rsp) i) = true ∧ authority.readable (atByte (s.regs.get .rsp) i)

set_option maxHeartbeats 2400000 in
private theorem block_access_grant (base : Val) (s : Cpu) (authority : Authority)
    (limits : BlockAuthority base s authority) (off len : Nat)
    (pc : s.rip = atByte base off) (a : AccessForm) (known : blockAccessFits off len a = true) :
    let access := a.eval s (s.rip + BitVec.ofNat 64 len)
    ∀ p, DataByte access p → canonical p = true ∧ if access.write then authority.writable p else authority.readable p := by
  simp only [blockAccessFits, Bool.and_eq_true, ordinaryAddress, decide_eq_true_eq] at known
  obtain ⟨⟨index, segment⟩, allowed⟩ := known
  dsimp only
  intro p covered
  obtain ⟨j, inside, rfl⟩ := covered
  have count : j < a.bytes := inside
  change canonical (atByte (a.ea.addr s (s.rip + BitVec.ofNat 64 len)) j) = true ∧
    if a.write then authority.writable (atByte (a.ea.addr s (s.rip + BitVec.ofNat 64 len)) j)
      else authority.readable (atByte (a.ea.addr s (s.rip + BitVec.ofNat 64 len)) j)
  cases relative : a.ea.ripRel <;> cases baseReg : a.ea.base <;> simp only [relative, baseReg] at allowed
  all_goals try contradiction
  case true.none =>
    obtain ⟨readOnly, pos, width⟩ := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using allowed
    have writes : a.write = false := by simpa using readOnly
    have position : a.ea.addr s (s.rip + BitVec.ofNat 64 len) = base + 0x480#64 := by
      have displacement : BitVec.ofNat 64 a.ea.disp.toNat = a.ea.disp := by simp
      rw [show a.ea.addr s (s.rip + BitVec.ofNat 64 len) =
          (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) + a.ea.disp by
        simp [Ea.addr, Ea.offset, segment, relative, pc, atByte]]
      rw [← displacement, BitVec.add_assoc base, ← BitVec.ofNat_add, BitVec.add_assoc base, ← BitVec.ofNat_add, pos]
    rw [position, writes]
    exact limits.literal j (by omega)
  case false.some r =>
    have position : a.ea.addr s (s.rip + BitVec.ofNat 64 len) =
        atByte (s.regs.get r) a.ea.disp.toNat := by
      simp [Ea.addr, Ea.offset, index, segment, baseReg, relative, atByte]
    rw [position, atByte_add]
    cases r <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at allowed ⊢
    all_goals try contradiction
    case rdi =>
      obtain ⟨readOnly, bound⟩ := allowed
      have writes : a.write = false := by simpa using readOnly
      rw [writes]
      exact limits.key (a.ea.disp.toNat + j) (by omega)
    case rsi =>
      obtain ⟨readOnly, bound⟩ := allowed
      have writes : a.write = false := by simpa using readOnly
      rw [writes]
      exact limits.counter (a.ea.disp.toNat + j) (by omega)
    case rdx =>
      obtain ⟨readOnly, bound⟩ := allowed
      have writes : a.write = false := by simpa using readOnly
      rw [writes]
      exact limits.nonce (a.ea.disp.toNat + j) (by omega)
    case rcx =>
      obtain ⟨writes, bound⟩ := allowed
      rw [writes]
      exact limits.output (a.ea.disp.toNat + j) (by omega)
    case rsp =>
      obtain ⟨readOnly, bound⟩ := allowed
      have writes : a.write = false := by simpa using readOnly
      rw [writes]
      exact limits.link (a.ea.disp.toNat + j) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2900000 in
theorem permitted_block_step {base : Val} {s : Cpu} {off : Nat} {i : Instr} (pc : s.rip = atByte base off)
    (decoded : decodeAt off = some i) (authority : Authority) (limits : BlockAuthority base s authority) :
    ∃ accesses, accessed i s = some accesses ∧ PermittedAccesses authority s i accesses := by
  unfold decodeAt Crypto.Keccak256.instructionAt at decoded
  obtain ⟨sites, code, picked⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨site, found, resolved⟩ := Option.bind_eq_some_iff.mp picked
  have actual : site = (off, i) := Prod.ext (by simpa using List.find?_some found) (Option.some.inj resolved)
  have list := linked_block_grants
  rw [code] at list
  have h := List.all_eq_true.mp list site (List.mem_of_find?_eq_some found)
  simp only [actual, blockSiteFits, Bool.and_eq_true, decide_eq_true_eq] at h
  cases form : accessForms i with
  | none => simp [form] at h
  | some forms =>
    refine ⟨forms.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len)), by simp [accessed, form], ?_, ?_⟩
    · intro p inInstruction
      obtain ⟨j, hj, rfl⟩ := inInstruction
      change j < i.len at hj
      rw [pc]
      change canonical (atByte (atByte base off) j) = true ∧ authority.executable (atByte (atByte base off) j)
      rw [atByte_add]
      exact limits.code _ (by have : off + i.len ≤ blockSize := h.1; omega)
    · intro a inOperands
      obtain ⟨shape, member, rfl⟩ := List.mem_map.mp inOperands
      have fit : forms.all (blockAccessFits off i.len) = true := by simpa only [form, Option.map_some, Option.getD_some] using h.2
      exact block_access_grant base s authority limits off i.len pc shape (List.all_eq_true.mp fit _ member)

end Crypto.ChaCha20.X86_64
