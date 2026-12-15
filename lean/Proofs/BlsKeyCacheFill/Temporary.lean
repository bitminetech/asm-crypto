import Proofs.BlsKeyCacheFill.Buffers
import Proofs.BlsEthAggregatePubkeys.Stack

namespace Crypto.BlsKeyCacheFill

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)

structure Space (r : Request) (i : Nat) (f : Stack) : Prop where
  valid : r.Valid
  active : r.active i
  good : f.Good
  apart : Apart r f.area

variable {r : Request} {i : Nat} {f : Stack} {m n : Arm64.Memory}

theorem Space.temp (h : Space r i f) :
    (⟨f.low,96⟩ : Region).Valid ∧
      ∀ p, (⟨f.low,96⟩ : Region).Contains p → f.area.Contains p := by
  have fits : f.child + 0 + 96 ≤ f.bytes := by
    have := h.good.fits
    unfold Stack.bytes
    omega
  have e : f.part (f.child + 0) 96 = ⟨f.low,96⟩ := by simpa using f.base 0 96
  rw [← e]
  exact ⟨h.good.extent _ _ fits,h.good.inside _ _ fits⟩

theorem Space.point (h : Space r i f) : Buffers ((r.slot i).base+56#64) f.low 12 :=
  point_buffers h.valid h.active h.apart h.temp.1 h.temp.2

theorem Space.key (h : Space r i f) : Buffers ((r.slot i).base+8#64) (r.input i).base 6 :=
  key_buffers h.valid h.active

theorem Space.miss (h : Space r i f) (no : ¬(r.entryAt m i).hit (r.keyAt m i))
    (frame : Outside f.area m n) : ¬(r.entryAt n i).hit (r.keyAt n i) := by
  have old := h.valid.entry_eq (m := n) (n := m) h.active
    (fun p hp => frame p (fun a => h.apart.1 p ⟨h.valid.slot_inside h.active p hp,a⟩))
  have key := h.valid.key_eq (m := n) (n := m) h.active
    (fun p hp => frame p (h.apart.2 p (.inr ⟨i,h.active,hp⟩)))
  rw [old,key]
  exact no

variable {d a : Word} {size : Nat}

theorem CopyAccess.keep (h : CopyAccess m d a size) (base : Word) (words : Nat → Word) (n : Nat) :
    CopyAccess (writeWords m base words n) d a size :=
  ⟨fun j => writeWords_canRead _ _ _ _ _ _ (h.read j),
    fun j => (writeWords_canWrite _ _ _ _ _ _).trans (h.write j)⟩

theorem CopyAccess.tag (h : CopyAccess m d a size) (base v : Word) :
    CopyAccess (m.write64 base v) d a size := by
  have e : m.write64 base v = writeWords m base (fun _ => v) 1 := by simp [writeWords]
  rw [e]
  exact h.keep _ _ _

theorem CopyAccess.point (h : CopyAccess m d a size) (base src : Word) :
    CopyAccess (copyWords m base src 12) d a size := h.keep _ _ _

end Crypto.BlsKeyCacheFill
