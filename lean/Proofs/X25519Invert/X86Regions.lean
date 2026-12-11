import Proofs.X25519Invert.X86BoundaryGrants
import Proofs.X25519Invert.X86LoopFrame
import Proofs.Poly1305.X86MacStart

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Poly1305.X86_64 (Readable Writable DataPermitted DataGrants callerStack callerEnter push_grants
  data_grants_append readWord writeWord word_read_permitted word_write_permitted)

def fullStack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 200
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def resultRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩

structure EntryRegions (a : Authority) (s : Cpu) : Prop where
  available : 200 ≤ (s.regs.get .rsp).toNat
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  linkValid : (returnSlot s).Valid
  inputValid : (inputRegion s).Valid
  resultValid : (resultRegion s).Valid
  inputAligned : (s.regs.get .rdi).toNat % 8 = 0
  resultAligned : (s.regs.get .rsi).toNat % 8 = 0
  inputApart : (fullStack s).Disjoint (inputRegion s)
  resultApart : (fullStack s).Disjoint (resultRegion s)
  inputResultApart : (inputRegion s).Disjoint (resultRegion s)
  resultSeparateLink : (resultRegion s).Disjoint (returnSlot s)
  stackRead : ∀ p, (fullStack s).Contains p → Readable a p
  stackWrite : ∀ p, (fullStack s).Contains p → Writable a p
  linkRead : ∀ p, (returnSlot s).Contains p → Readable a p
  inputRead : ∀ p, (inputRegion s).Contains p → Readable a p
  outputWrite : ∀ p, (resultRegion s).Contains p → Writable a p

theorem EntryRegions.stack_valid {a : Authority} {s : Cpu} (r : EntryRegions a s) :
    (fullStack s).Valid := stackRegion_valid _ _ r.available

theorem EntryRegions.stack_read_word {a : Authority} {s : Cpu} (r : EntryRegions a s)
    (offset : Nat) (fits : offset + 8 ≤ 200) :
    DataPermitted a (readWord ((fullStack s).base + BitVec.ofNat 64 offset)) := by
  apply word_read_permitted
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact r.stackRead _ (caller_region_contains_offset _ r.stack_valid _ (by change _ < 200; omega))

theorem EntryRegions.stack_write_word {a : Authority} {s : Cpu} (r : EntryRegions a s)
    (offset : Nat) (fits : offset + 8 ≤ 200) :
    DataPermitted a (writeWord ((fullStack s).base + BitVec.ofNat 64 offset)) := by
  apply word_write_permitted
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact r.stackWrite _ (caller_region_contains_offset _ r.stack_valid _ (by change _ < 200; omega))

theorem stack_coordinates (s : Cpu) :
    callerStack s 72#64 = (fullStack s).base + 80#64 := by
  change s.regs.get .rsp - 48#64 - 72#64 = (s.regs.get .rsp - 200#64) + 80#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem loop_grants {a : Authority} {s head : Cpu} (r : EntryRegions a s)
    (stack : head.regs.get .rsp = callerStack s 72#64)
    (source : head.regs.get .r13 = s.regs.get .rdi) : StackGrants a head := by
  rw [stack_coordinates] at stack
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 from rfl, ← BitVec.ofNat_add]
    exact r.stack_read_word _ (by have := i.isLt; omega)
  · intro i
    rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 from rfl, ← BitVec.ofNat_add]
    exact r.stack_write_word _ (by have := i.isLt; omega)
  · intro i j
    rw [stack, BitVec.add_sub_cancel, source]
    have covers : 0 + 64 ≤ (fullStack s).bytes := by change 64 ≤ 200; omega
    have range := caller_outside_delta _ (regionSlice_valid _ 0 64 r.stack_valid covers) _
      (fun contained => r.inputApart _ ⟨regionSlice_inside _ 0 64 r.stack_valid covers _ contained,
        caller_region_contains_offset _ r.inputValid (8 * i.val + j.val) (by change _ < 32; have := i.isLt; have := j.isLt; omega)⟩)
    simpa only [regionSlice, inputRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using range
  · intro i
    rw [source]
    apply word_read_permitted
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact r.inputRead _ (caller_region_contains_offset _ r.inputValid _ (by change _ < 32; have := i.isLt; omega))
  · intro i
    rw [stack, BitVec.add_assoc ((fullStack s).base) 80#64 32#64,
      show 80#64 + 32#64 = BitVec.ofNat 64 112 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact r.stack_read_word _ (by have := i.isLt; omega)
  · intro i
    rw [stack, BitVec.add_assoc ((fullStack s).base) 80#64 32#64,
      show 80#64 + 32#64 = BitVec.ofNat 64 112 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact r.stack_write_word _ (by have := i.isLt; omega)
  · intro i
    rw [stack, BitVec.add_sub_cancel]
    exact r.stack_read_word _ (by have := i.isLt; omega)
  · intro i
    rw [stack, BitVec.add_sub_cancel]
    exact r.stack_write_word _ (by have := i.isLt; omega)
  · rw [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, show 80#64 + -8#64 = BitVec.ofNat 64 72 by decide]
    exact r.stack_read_word 72 (by decide)
  · rw [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, show 80#64 + -8#64 = BitVec.ofNat 64 72 by decide]
    exact r.stack_write_word 72 (by decide)

theorem enter_grants {a : Authority} {s : Cpu} (r : EntryRegions a s) (live : s.ms = none) :
    DataGrants a (callerEnter 72#64 4) s := by
  rw [callerEnter, data_grants_append]
  refine ⟨push_grants _ _ _ live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  intro i hi j hj _
  have bounded : i < 48 := by exact hi
  have dst : s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (fullStack s).base + BitVec.ofNat 64 (192 - i + j) := by
    change s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      s.regs.get .rsp - 200#64 + BitVec.ofNat 64 (192 - i + j)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [dst]
  exact r.stackWrite _ (caller_region_contains_offset _ r.stack_valid _ (by change 192 - i + j < 200; omega))

end Crypto.X25519.Invert.X86_64
