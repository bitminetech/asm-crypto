import Proofs.BlsFp12MulStandard.X86Context
import Proofs.BlsFp2Inverse.X86Memory
import Proofs.BlsFp12MulStandard.X86Schedule
import Proofs.BlsFp6Inverse.X86ChildBounds

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event savedReg)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure ChildResult {base : Val} (c : Invocation base) (s t : Cpu) (site : Site)
    (trace : List Event) : Prop where
  path : Path c.cpu c.authority s trace t
  step : Step (layout c.cpu) site (byteView s.mem) (byteView t.mem)
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)

theorem operand_alias (l : Layout) (v : l.Valid) (d : Destination) (a : Operand) :
    l.address d.group d.index = l.address a.group a.index ∨
      (l.field d.group d.index).Disjoint (l.field a.group a.index) := by
  by_cases group : d.group = a.group
  · by_cases index : d.index = a.index
    · exact .inl (by rw [group, index])
    · exact .inr (fields_disjoint v (by simp [Destination.writable]) (.inr index))
  · exact .inr (fields_disjoint v (by simp [Destination.writable]) (.inl group))

theorem field_child {l : Layout} (v : l.Valid) (g : Group) (i : Fin 2) :
    l.child.Disjoint (l.field g i) :=
  fun p h => v.childApart g p ⟨h.1, field_inside v g i p h.2⟩

theorem nested_stack_aligned {base : Val} (c : Invocation base) {s : Cpu} {site off}
    (entry : Entered c.cpu s site off) : (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [entry.sp]
  change (c.cpu.regs.get .rsp - 1208#64 - 8#64).toNat % 16 = 8
  have align := c.stackAligned
  bv_omega

theorem field_aligned {base : Val} (c : Invocation base) (g : Group) (i : Fin 2) :
    ((layout c.cpu).address g i).toNat % 8 = 0 := by
  have work : ((layout c.cpu).base .scratch).toNat % 8 = 0 := by
    change (c.cpu.regs.get .rsp - 1208#64).toNat % 8 = 0
    have align := c.stackAligned
    bv_omega
  have start : ((layout c.cpu).base g).toNat % 8 = 0 := by
    cases g
    · exact c.inputAligned
    · exact c.otherAligned
    · exact work
    · change (((layout c.cpu).base .scratch) + 576#64).toNat % 8 = 0
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
        work]
      rfl
    · exact c.outputAligned
  rw [Layout.address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, start, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

def nestedStack (s : Cpu) (bytes : Nat) : Region := ⟨s.regs.get .rsp - BitVec.ofNat 64 bytes, bytes⟩

theorem child_stack_slice {origin s : Cpu} {site off} (entry : Entered origin s site off)
    (bytes : Nat) (fit : bytes ≤ 1704) : nestedStack s bytes = regionSlice (frame origin) (1704 - bytes) bytes := by
  unfold nestedStack regionSlice
  rw [entry.sp]
  change (⟨origin.regs.get .rsp - 1208#64 - 8#64 - BitVec.ofNat 64 bytes, bytes⟩ : Region) =
    ⟨origin.regs.get .rsp - 2920#64 + BitVec.ofNat 64 (1704 - bytes), bytes⟩
  have sum : BitVec.ofNat 64 (1704 - bytes) + BitVec.ofNat 64 bytes = 1704#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fit]
  simp only [Region.mk.injEq, and_true]
  bv_omega

theorem child_stack_valid {base : Val} (c : Invocation base) {s : Cpu} {site off}
    (entry : Entered c.cpu s site off) (bytes : Nat) (fit : bytes ≤ 1704) :
    (nestedStack s bytes).Valid := by
  rw [child_stack_slice entry bytes fit]
  exact regionSlice_valid _ _ _ (frame_valid c) (by change 1704 - bytes + bytes ≤ 2920; omega)

theorem child_stack_inside {base : Val} (c : Invocation base) {s : Cpu} {site off}
    (entry : Entered c.cpu s site off) (bytes : Nat) (fit : bytes ≤ 1704) (p : Val)
    (member : (nestedStack s bytes).Contains p) : (layout c.cpu).child.Contains p := by
  rw [child_stack_slice entry bytes fit] at member
  rw [child_slice]
  have loc : regionSlice (frame c.cpu) (1704 - bytes) bytes =
      regionSlice (regionSlice (frame c.cpu) 0 1712) (1704 - bytes) bytes := by
    simp [regionSlice]
  rw [loc] at member
  exact regionSlice_inside _ _ _
    (regionSlice_valid _ _ _ (frame_valid c) (by decide : 0 + 1712 ≤ 2920))
    (by change 1704 - bytes + bytes ≤ 1712; omega) p member

theorem child_stack_link {base : Val} (c : Invocation base) {s : Cpu} {site off}
    (entry : Entered c.cpu s site off) (bytes : Nat) (fit : bytes ≤ 1704) :
    (nestedStack s bytes).Disjoint (⟨s.regs.get .rsp, 8⟩ : Region) := by
  rw [child_stack_slice entry bytes fit, link_slice entry]
  exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by change 1704 - bytes + bytes ≤ 1704; omega) (by decide : 1704 + 8 ≤ 2920)

theorem context_after_child {base : Val} {c : Invocation base} {s t : Cpu} {site events}
    (ctx : Context c.cpu s) (result : ChildResult c s t site events) : Context c.cpu t := by
  apply ctx.advance (c := c)
  intro p held
  exact result.step.outside p (fun h => held (.inr (child_inside c p h)))
    (fun h => held (output_exclusive c site.destination p h))

set_option maxHeartbeats 1500000 in
theorem child_return_canonical {base : Val} (c : Invocation base) {s : Cpu} {site off}
    (entry : Entered c.cpu s site off) (member : (site, off) ∈ stages) :
    canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
  rw [entry.continuation, c.pc]
  exact c.canonicalLink (site, off) member

end Crypto.BlsFp12MulStandard.X86_64
