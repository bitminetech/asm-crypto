import Proofs.Ed25519PointDecode.X86NativeReplay

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.FePow.X86_64 (Fetched LinkedReplay multiplierOffset childInstructions)

open private decoded_extent fetchAt from Proofs.X86_64.FieldReplay in
private theorem wrapper_offset_le {base : Val} {s : Cpu} {i : Instr}
    (found : Crypto.X86_64.FieldReplay.fetch Crypto.Ed25519.FePow.X86_64.powerDecode
      Crypto.Ed25519.FePow.X86_64.instructions base s = some i) :
    (s.rip - base).toNat ≤ byteLength Crypto.Ed25519.FePow.X86_64.instructions := by
  unfold Crypto.X86_64.FieldReplay.fetch fetchAt at found
  obtain ⟨_, located, _⟩ := Option.bind_eq_some_iff.mp found
  exact Nat.le_trans (Nat.le_add_right _ _) (decoded_extent located)

open private decoded_extent fetchAt from Proofs.Poly1305.X86Replay in
private theorem multiply_offset_le {base : Val} {s : Cpu} {i : Instr}
    (found : Crypto.Poly1305.X86_64.fetch childInstructions base s = some i) :
    (s.rip - base).toNat ≤ byteLength childInstructions := by
  unfold Crypto.Poly1305.X86_64.fetch fetchAt at found
  obtain ⟨_, located, _⟩ := Option.bind_eq_some_iff.mp found
  exact Nat.le_trans (Nat.le_add_right _ _) (decoded_extent located)

private theorem power_fetch_unique {base : Val} {s : Cpu} {i j : Instr}
    (left : Fetched base s i) (right : Fetched base s j) : i = j := by
  have separate {a b : Instr} (wrap : Crypto.X86_64.FieldReplay.fetch Crypto.Ed25519.FePow.X86_64.powerDecode
        Crypto.Ed25519.FePow.X86_64.instructions base s = some a)
      (mul : Crypto.Poly1305.X86_64.fetch childInstructions
        (base + BitVec.ofNat 64 multiplierOffset) s = some b) : False := by
    have hw := wrapper_offset_le wrap
    have hm := multiply_offset_le mul
    have offset := address_reconstruct (base + BitVec.ofNat 64 multiplierOffset) s.rip
    have delta : s.rip - base =
        BitVec.ofNat 64 (multiplierOffset + (s.rip - (base + BitVec.ofNat 64 multiplierOffset)).toNat) := by
      rw [BitVec.ofNat_add]
      bv_omega
    rw [delta, BitVec.toNat_ofNat] at hw
    have fits : multiplierOffset + byteLength childInstructions < 2^64 := by decide +kernel
    have before : byteLength Crypto.Ed25519.FePow.X86_64.instructions < multiplierOffset := by decide +kernel
    rw [Nat.mod_eq_of_lt (by omega)] at hw
    omega
  cases left with
  | wrapper a =>
    cases right with
    | wrapper b => exact Option.some.inj (a.symm.trans b)
    | multiply b => exact False.elim (separate a b)
  | multiply a =>
    cases right with
    | wrapper b => exact False.elim (separate b a)
    | multiply b => exact Option.some.inj (a.symm.trans b)

theorem power_trace_unique {base : Val} {auth : Crypto.Baseline.Authority} {s out : Cpu} {a b : List Event}
    (one : LinkedReplay base auth s a out) (other : LinkedReplay base auth s b out)
    (done : ∀ i, ¬Fetched base out i) : a = b := by
  induction one generalizing b with
  | nil =>
    cases other with
    | nil => rfl
    | step _ fetched _ _ _ _ => exact False.elim (done _ fetched)
  | step _ fetched _ accesses _ _ ih =>
    cases other with
    | nil => exact False.elim (done _ fetched)
    | step _ fetched' _ accesses' _ rest =>
      cases power_fetch_unique fetched fetched'
      cases Option.some.inj (accesses.symm.trans accesses')
      rw [ih rest done]

end Crypto.Ed25519.PointDecode.X86_64

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.FePow.X86_64 (Fetched multiplierOffset childInstructions)

theorem powerReturned_noFetch {base : Val} {out : Cpu} (pc : out.rip = base + 424#64) :
    ∀ i, ¬Fetched (powBase base) out i := by
  intro i found
  cases found with
  | wrapper fetched =>
    have h := wrapper_offset_le fetched
    rw [pc] at h
    have off : base + 424#64 - powBase base = (424#64 - BitVec.ofNat 64 powOffset) := by
      unfold powBase
      bv_omega
    rw [off] at h
    exact (by decide +kernel : ¬((424#64 - BitVec.ofNat 64 powOffset).toNat ≤
      byteLength Crypto.Ed25519.FePow.X86_64.instructions)) h
  | multiply fetched =>
    have h := multiply_offset_le fetched
    rw [pc] at h
    have off : base + 424#64 - (powBase base + BitVec.ofNat 64 multiplierOffset) =
        (424#64 - BitVec.ofNat 64 (powOffset + multiplierOffset)) := by
      unfold powBase
      rw [BitVec.ofNat_add]
      bv_omega
    rw [off] at h
    exact (by decide +kernel : ¬((424#64 - BitVec.ofNat 64 (powOffset + multiplierOffset)).toNat ≤
      byteLength childInstructions)) h

end Crypto.Ed25519.PointDecode.X86_64
