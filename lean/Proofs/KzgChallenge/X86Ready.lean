import Proofs.KzgChallenge.X86Replay
import Proofs.KzgChallenge.X86Transcript
import Proofs.HMACSHA256.X86FrameTrace

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (RangeReady saveCode savedBase routineAddress HmacRoutine frame_prologue_ready
  PermittedAccesses localAccesses)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)

theorem ready_of_hmac_range {r : Crypto.HMACSHA256.Routine} {base : Val} {authority : Authority}
    {offset : Nat} {s : Cpu} {ops : List Instr} (ready : RangeReady r base authority offset s ops) :
    Ready authority s ops := by
  induction ops generalizing offset s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨_, _, _, _, _, _, live, _, rights, rest⟩ := ready
    exact ⟨live, rights, ih rest⟩

theorem text_byte {image : Image} {base : Val} {a : Authority}
    (text : CodeAuthority (chunks image) base a)
    {s : Cpu} {off len : Nat} (pc : s.rip = base + BitVec.ofNat 64 off)
    (range : off + len ≤ byteLength (chunks image)) :
    ∀ p, DataByte ⟨false, s.rip, len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨i, hi, rfl⟩
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact text.code (off + i) (by change i < len at hi; omega)

theorem code_byte {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} {off len : Nat} (pc : s.rip = base + BitVec.ofNat 64 off)
    (range : off + len ≤ byteLength (chunks image)) :
    ∀ p, DataByte ⟨false, s.rip, len⟩ p → canonical p = true ∧ c.authority.executable p :=
  text_byte c.wrapper_authority pc range

theorem writable_word {image : Image} {base : Val} (c : Invocation image base)
    {r : Region} (member : r ∈ exclusiveRegions c.cpu) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    ∀ p, DataByte ⟨true, r.base + BitVec.ofNat 64 off, 8⟩ p → canonical p = true ∧ c.authority.writable p := by
  rintro _ ⟨i, hi, rfl⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have valid := c.valid r (List.mem_append_right _ member)
  have inside := caller_region_contains_offset r valid (off + i) (by change i < 8 at hi; omega)
  exact ⟨c.canonicalData _ (.inr ⟨_, member, inside⟩), c.writable _ ⟨_, member, inside⟩⟩

theorem readable_word {image : Image} {base : Val} (c : Invocation image base)
    {r : Region} (member : r ∈ sharedRegions image base c.cpu) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    ∀ p, DataByte ⟨false, r.base + BitVec.ofNat 64 off, 8⟩ p → canonical p = true ∧ c.authority.readable p := by
  rintro _ ⟨i, hi, rfl⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have valid := c.valid r (List.mem_append_left _ member)
  have inside := caller_region_contains_offset r valid (off + i) (by change i < 8 at hi; omega)
  exact ⟨c.canonicalData _ (.inl ⟨_, member, inside⟩), c.readable _ (.inl ⟨_, member, inside⟩)⟩

theorem one_access {a : Authority} {s : Cpu} {i : Instr} {d : DataAccess}
    (code : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p)
    (data : ∀ p, DataByte d p → canonical p = true ∧ if d.write then a.writable p else a.readable p) :
    PermittedAccesses a s i [d] := by
  refine ⟨code, ?_⟩
  intro x found p hit
  obtain rfl := List.mem_singleton.mp found
  exact data p hit

private theorem frame_region {image : Image} {base : Val} (c : Invocation image base) :
    (regionSlice (ownedStack c.cpu) 520 48).base = savedBase c.cpu := by
  change c.cpu.regs.get .rsp - 568#64 + 520#64 = c.cpu.regs.get .rsp - 48#64
  bv_omega

theorem save_ready {image : Image} {base : Val} {a : Authority} {s : Cpu}
    (text : CodeAuthority (chunks image) base a) (pc : s.rip = base)
    (live : s.ms = none) (df : s.flags.df = false)
    (write : ∀ j < 48, canonical (savedBase s + BitVec.ofNat 64 j) = true ∧
      a.writable (savedBase s + BitVec.ofNat 64 j)) :
    Ready a s (saveCode .key) := by
  let label := HmacRoutine.key.image
  let synthetic := base - BitVec.ofInt 64 label.offset
  have address : routineAddress synthetic label = base := by
    unfold routineAddress synthetic
    rw [BitVec.sub_add_cancel]
  have covered : label.image.size ≤ byteLength (chunks image) := by
    cases image <;> decide +kernel
  refine ready_of_hmac_range (frame_prologue_ready .key synthetic a s
    (pc.trans address.symm) live df ?_ write)
  · intro i hi
    rw [address]
    exact text.code i (lt_of_lt_of_le hi covered)

theorem prologue_ready {image : Image} {base : Val} (c : Invocation image base) :
    Ready c.authority c.cpu (saveCode .key) := by
  refine save_ready c.wrapper_authority c.pc c.live c.direction ?_
  · intro j hj
    have member : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
    have valid := c.valid _ (List.mem_append_right _ member)
    let part := regionSlice (ownedStack c.cpu) 520 48
    rw [← frame_region c]
    have h : part.Contains (part.base + BitVec.ofNat 64 j) :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ valid (by change _ ≤ 568; decide)) _ hj
    have inside := regionSlice_inside _ _ _ valid (by change _ ≤ 568; decide) _ h
    exact ⟨c.canonicalData _ (.inr ⟨_, member, inside⟩), c.writable _ ⟨_, member, inside⟩⟩

end Crypto.Kzg.Challenge.X86_64
