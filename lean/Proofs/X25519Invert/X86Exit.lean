import Proofs.X25519Invert.X86Entry

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (returnSlots returnCode popInstruction pop_step restoreSlot release_step releaseFrame)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted Readable callerStack readWord writeWord word_read_permitted word_write_permitted)

theorem finish_separation {a : Authority} {s current : Cpu} (r : EntryRegions a s)
    (stack : current.regs.get .rsp = callerStack s 72#64) (dst : current.regs.get .rbx = s.regs.get .rsi) :
    ∀ i < 4, ∀ j : Fin 8, 32 ≤
      (((current.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val) -
        current.regs.get .rbx)).toNat := by
  intro i hi j
  rw [stack, stack_coordinates, dst, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  apply caller_outside_delta _ r.resultValid
  intro inside
  exact r.resultApart _ ⟨caller_region_contains_offset _ r.stack_valid _ (by change _ < 200; have := j.isLt; omega), inside⟩

theorem finish_grants {a : Authority} {s current : Cpu} (r : EntryRegions a s) (live : current.ms = none)
    (stack : current.regs.get .rsp = callerStack s 72#64) (dst : current.regs.get .rbx = s.regs.get .rsi) :
    DataGrants a finishBody current := by
  rw [finish_split]
  apply copy_grants_with a current .rcx .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4 live
    (by decide) (by decide)
  · intro i hi
    rw [stack, stack_coordinates, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 from rfl, ← BitVec.ofNat_add]
    exact r.stack_read_word _ (by omega)
  · intro i hi
    rw [dst, Nat.zero_add]
    apply word_write_permitted
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact r.outputWrite _ (caller_region_contains_offset _ r.resultValid _ (by change _ < 32; omega))

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1), Readable a (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  induction slots generalizing s with
  | nil =>
    exact ⟨⟨[readWord (s.regs.get .rsp)], rfl, fun q h => by
      obtain rfl := List.mem_singleton.mp h
      exact word_read_permitted (fun i hi => bytes i (by simpa using hi))⟩, trivial⟩
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, DataGrants]
    refine ⟨⟨[readWord (s.regs.get .rsp)], rfl, fun q h => ?_⟩, ?_⟩
    · obtain rfl := List.mem_singleton.mp h
      exact word_read_permitted (fun i hi => bytes i (by simp; omega))
    · rw [pop_step _ _ live]
      apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
      intro i hi
      have sp : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
        rw [restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self), Regs.get_set_same]
      rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact bytes _ (by simp; omega)

theorem return_grants {a : Authority} {s ready : Cpu} (r : EntryRegions a s) (live : ready.ms = none)
    (stack : ready.regs.get .rsp = callerStack s 72#64) : DataGrants a (returnCode 72#64 4) ready := by
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply pop_grants _ (releaseFrame ready 72#64 4) returnSlots (by exact live) (by decide +kernel)
  intro i hi
  have bounded : i < 56 := hi
  have position : (releaseFrame ready 72#64 4).regs.get .rsp = (fullStack s).base + 152#64 := by
    rw [releaseFrame, Regs.get_set_same, stack, stack_coordinates, BitVec.add_assoc]
    rfl
  by_cases h : i < 48
  · rw [position, BitVec.add_assoc, ← show BitVec.ofNat 64 152 = 152#64 from rfl, ← BitVec.ofNat_add]
    exact r.stackRead _ (caller_region_contains_offset _ r.stack_valid _ (by change _ < 200; omega))
  · have atLink : (releaseFrame ready 72#64 4).regs.get .rsp + BitVec.ofNat 64 i =
        (returnSlot s).base + BitVec.ofNat 64 (i - 48) := by
      have expand : BitVec.ofNat 64 i = BitVec.ofNat 64 48 + BitVec.ofNat 64 (i - 48) := by
        rw [← BitVec.ofNat_add]
        congr 1
        omega
      rw [position, expand, ← BitVec.add_assoc]
      change s.regs.get .rsp - 200#64 + 152#64 + 48#64 + _ = s.regs.get .rsp + _
      congr 1
      rw [BitVec.add_assoc, show 152#64 + 48#64 = 200#64 from rfl, BitVec.sub_add_cancel]
    rw [atLink]
    exact r.linkRead _ (caller_region_contains_offset _ r.linkValid _ (by change _ < 8; omega))

end Crypto.X25519.Invert.X86_64
