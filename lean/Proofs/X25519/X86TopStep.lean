import Proofs.X25519.X86TopEffects

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded localAccesses operationChecked operation_checked)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)

theorem NativeReplay.append {base : Val} {scope : BorrowScope} {a : Authority} {s t u : Cpu}
    {before after : List Event} (left : NativeReplay base scope a s before t)
    (right : NativeReplay base scope a t after u) :
    NativeReplay base scope a s (before ++ after) u := by
  induction left with
  | nil => exact right
  | cons here _ rest => exact .cons here (rest right)

theorem bytes_loaded_overlay {scope : BorrowScope} {addr : Val} {s : Cpu} {m : Mem}
    {bytes : List (Array UInt8)} (code : loaded bytes addr s)
    (inScope : ∀ j < byteLength bytes, scope.protected (addr + BitVec.ofNat 64 j))
    (same : KeepsBorrowed scope s.mem.read m.read) :
    loaded bytes addr {s with mem := m} := by
  intro j hj
  exact (congrArg UInt8.ofBitVec (same _ (inScope j hj))).trans (code j hj)

theorem fetched_main {base : Val} {scope : BorrowScope} {s : Cpu} {off : Nat} {i : Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (bound : off < 2 ^ 64)
    (decoded : decodeAt off = some i) (code : loaded instructions base s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j)) :
    LinkedFetch base scope s i := fun m same =>
  .main (fetch_loaded (s := {s with mem := m}) pc bound (bytes_loaded_overlay code held same) decoded)

theorem main_fetch_allowed {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (decoded : decodeAt off = some i)
    (rights : CodeAuthority instructions base a) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  obtain ⟨site⟩ := decoded_bytes decoded
  have sizes := congrArg byteLength site.partition
  have atStart : off = byteLength site.before := by simpa using site.address
  have inside : off + i.len ≤ byteLength instructions := by
    rw [atStart, ← site.size]
    simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at sizes ⊢
    omega
  rintro _ ⟨j, hj, rfl⟩
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by change j < i.len at hj; omega)

theorem main_step {base : Val} {scope : BorrowScope} {a : Authority}
    {s : Cpu} {off : Nat} {i : Instr} {data : List DataAccess}
    (pc : s.rip = base + BitVec.ofNat 64 off) (bound : off < 2 ^ 64)
    (decoded : decodeAt off = some i) (code : loaded instructions base s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (rights : CodeAuthority instructions base a) (live : s.ms = none)
    (seen : siteAccesses s i = some data) (effect : SafeEffect s i data)
    (operands : ∀ e ∈ data, ∀ p, DataByte e p →
      canonical p = true ∧ (if e.write then a.writable p else a.readable p)) :
    NativeReplay base scope a s [(s.rip, i, data)] (step i s) :=
  .cons ⟨live, fetched_main pc bound decoded code held, seen, ⟨main_fetch_allowed pc decoded rights, operands⟩,
    effect⟩ (.nil _)

theorem main_extra {base : Val} {scope : BorrowScope} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (bound : off < 2 ^ 64)
    (decoded : decodeAt off = some i) (code : loaded instructions base s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (rights : CodeAuthority instructions base a) (live : s.ms = none) (extra : ExtraForm i) :
    NativeReplay base scope a s [(s.rip, i, [])] (step i s) :=
  main_step pc bound decoded code held rights live (extra_accesses extra _) (extra_effect extra _ live)
    (fun _ empty => nomatch empty)

end Crypto.X25519.Ladder.X86_64
