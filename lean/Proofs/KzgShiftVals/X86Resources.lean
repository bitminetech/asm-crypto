import Proofs.KzgShiftVals.X86Arguments
import Proofs.KzgFrInverse.X86ProductTrace

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView byteView_read)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted CallGrants Inputs savedBase pushed pushed_byte poolRegion leftRegion rightRegion
  resultRegion scratchRegion linkRegion pushed_words pack_words wordsAt correctionConstants constantWord)
open Crypto.Kzg.FrMul (x86ModulusOffset pack)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

theorem region_data (authority : Authority) (r : Region) (valid : r.Valid) (write : Bool)
    (grant : ∀ p, r.Contains p → canonical p = true ∧ (if write then authority.writable p else authority.readable p))
    (off width : Nat) (space : off + width ≤ r.bytes) :
    DataPermitted authority ⟨write, r.base + BitVec.ofNat 64 off, width⟩ := by
  rintro _ ⟨j, inside, rfl⟩
  change j < width at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant _ (caller_region_contains_offset _ valid _ (by omega))

theorem pushed_word {s : Cpu} (r : Region) (valid : r.Valid) (scratch : (scratchRegion s).Valid)
    (apart : (scratchRegion s).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (pushed s).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  let p := r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i
  have inside : r.Contains p := by
    dsimp [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  have outside : ¬(scratchRegion s).Contains p := fun h => apart p ⟨h, inside⟩
  have stable := pushed_byte s p (caller_outside_delta _ scratch p outside)
  have value := read8_of_cell _ stable
  simpa only [byteView_read] using value

def spillArea (s : Cpu) := regionSlice (stackArea s) 0 40
def innerLink (s : Cpu) := regionSlice (stackArea s) 40 8
def innerStack (s : Cpu) := regionSlice (stackArea s) 0 48
def temporaryArea (s : Cpu) := regionSlice (stackArea s) 80 32

theorem temporary_base (s : Cpu) : (temporaryArea s).base = (powerArea s).base + 32#64 := by
  change s.regs.get .rsp - 168#64 + 80#64 = s.regs.get .rsp - 120#64 + 32#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem temporary_inside {base : Val} (c : Invocation base) (p : Val)
    (inside : (temporaryArea c.cpu).Contains p) : (stackArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stack_valid (by decide : 80 + 32 ≤ 168) p inside

def savedArea (s : Cpu) := regionSlice (stackArea s) 120 48

theorem power_slice (s : Cpu) : regionSlice (stackArea s) 48 32 = powerArea s :=
  stackRegion_slice _ _ _ _ (by decide)

theorem area_valid {base : Val} (c : Invocation base) {offset bytes : Nat}
    (fits : offset + bytes ≤ 168) : (regionSlice (stackArea c.cpu) offset bytes).Valid :=
  regionSlice_valid _ _ _ c.stack_valid fits

theorem area_inside {base : Val} (c : Invocation base) {offset bytes : Nat}
    (fits : offset + bytes ≤ 168) (p : Val) (inside : (regionSlice (stackArea c.cpu) offset bytes).Contains p) :
    (stackArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stack_valid fits p inside

theorem stack_data {base : Val} (c : Invocation base) (write : Bool) (off width : Nat) (fits : off + width ≤ 168) :
    DataPermitted c.authority ⟨write, (stackArea c.cpu).base + BitVec.ofNat 64 off, width⟩ := by
  apply region_data c.authority _ c.stack_valid write _ off width fits
  cases write
  · exact fun p inside => c.readable p (.inr (.inl inside))
  · exact fun p inside => c.writable p (.inl inside)

theorem inner_stack {s t : Cpu} (sp : t.regs.get .rsp = (powerArea s).base - 8#64) :
    Crypto.Kzg.FrMul.X86_64.stackRegion t = innerStack s := by
  change (⟨t.regs.get .rsp - 40#64, 48⟩ : Region) = regionSlice (stackArea s) 0 48
  rw [sp]
  change (⟨s.regs.get .rsp - 120#64 - 8#64 - 40#64, 48⟩ : Region) =
    ⟨s.regs.get .rsp - 168#64 + 0#64, 48⟩
  simp only [BitVec.sub_sub, BitVec.add_zero]
  rfl

theorem inner_spill {s t : Cpu} (sp : t.regs.get .rsp = (powerArea s).base - 8#64) :
    scratchRegion t = spillArea s :=
  congrArg (fun r : Region => (⟨r.base, 40⟩ : Region)) (inner_stack sp)

theorem inner_link {s t : Cpu} (sp : t.regs.get .rsp = (powerArea s).base - 8#64) :
    linkRegion t = innerLink s := by
  change (⟨t.regs.get .rsp, 8⟩ : Region) = regionSlice (stackArea s) 40 8
  rw [sp]
  change (⟨s.regs.get .rsp - 120#64 - 8#64, 8⟩ : Region) = ⟨s.regs.get .rsp - 168#64 + 40#64, 8⟩
  rw [BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem fixed_read {base : Val} (c : Invocation base) {r : Region} (member : r ∈ fixedRegions base c.cpu)
    (p : Val) (inside : r.Contains p) : canonical p = true ∧ c.authority.readable p :=
  c.readable p (Or.inl ⟨r, member, inside⟩)

theorem product_grants {base : Val} (c : Invocation base) (s : Cpu)
    (sp : s.regs.get .rsp = (powerArea c.cpu).base - 8#64)
    (left : (leftRegion s).Valid) (right : (rightRegion s).Valid) (out : (resultRegion s).Valid)
    (leftRead : ∀ p, (leftRegion s).Contains p → (scope base c.cpu c.n).protected p)
    (rightRead : ∀ p, (rightRegion s).Contains p → (scope base c.cpu c.n).protected p)
    (outWrite : ∀ p, (resultRegion s).Contains p → (scope base c.cpu c.n).exclusive p) :
    CallGrants c.authority (multiplyBase base) s := by
  have pool : poolRegion (multiplyBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off width fits
    exact region_data _ _ left false (fun p h => c.readable p (leftRead p h)) off width fits
  · intro off width fits
    exact region_data _ _ right false (fun p h => c.readable p (rightRead p h)) off width fits
  · intro off width fits
    exact region_data _ _ out true (fun p h => c.writable p (outWrite p h)) off width fits
  · intro off fits
    have atSpill := congrArg Region.base (inner_spill sp)
    change DataPermitted _ ⟨false, (scratchRegion s).base + BitVec.ofNat 64 off, 8⟩
    rw [atSpill]
    change DataPermitted _ ⟨false, (stackArea c.cpu).base + 0#64 + BitVec.ofNat 64 off, 8⟩
    rw [BitVec.add_zero]
    exact stack_data c false off 8 (by omega)
  · intro off fits
    have atSpill := congrArg Region.base (inner_spill sp)
    change DataPermitted _ ⟨true, (scratchRegion s).base + BitVec.ofNat 64 off, 8⟩
    rw [atSpill]
    change DataPermitted _ ⟨true, (stackArea c.cpu).base + 0#64 + BitVec.ofNat 64 off, 8⟩
    rw [BitVec.add_zero]
    exact stack_data c true off 8 (by omega)
  · have atLink := congrArg Region.base (inner_link sp)
    change DataPermitted _ ⟨false, (linkRegion s).base, 8⟩
    rw [atLink]
    exact stack_data c false 40 8 (by decide)
  · intro off width min max
    have split : multiplyBase base + BitVec.ofNat 64 off =
        (poolRegion (multiplyBase base)).base + BitVec.ofNat 64 (off - x86ModulusOffset) := by
      unfold poolRegion
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [Nat.add_sub_of_le min]
    rw [split]
    exact region_data _ _ (c.fixedValid _ pool) false (fixed_read c pool) _ _ (by change _ ≤ 40; omega)

end Crypto.Kzg.ShiftVals.X86_64
