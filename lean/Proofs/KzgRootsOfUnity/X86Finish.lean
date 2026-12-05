import Proofs.KzgRootsOfUnity.X86Loop

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg platformState)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.Kzg.FrInverse.X86_64 (afterPowerFrame saved_power execute_return return_grants same_cell_of_read read64_in_region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem saved_base (s : Cpu) : (savedArea s).base = savedBase s := by
  unfold savedArea stackArea
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

private theorem release_stack {s t : Cpu} (stack : t.regs.get .rsp = locals s) :
    t.regs.get .rsp + 72#64 = (savedArea s).base := by
  rw [stack, saved_base]
  unfold locals savedBase
  rw [show (120#64 : Val) = 48#64 + 72#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem epilogue_data {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd c t) : DataGrants c.authority exit t := by
  have saveValid : (savedArea s).Valid := regionSlice_valid _ _ _ c.stackValid (by change 248 + 48 ≤ 296; decide)
  apply return_grants (savedArea s).base 0 t 72#64 r.live
    (by simpa using release_stack r.stack) (by decide)
  intro j _ align fit p acquired
  obtain ⟨offset, within, rfl⟩ := acquired
  change offset < 8 at within
  by_cases link : j = 48
  · subst j
    have address : (savedArea s).base + BitVec.ofNat 64 48 = (linkArea s).base := by
      rw [saved_base]
      exact BitVec.sub_add_cancel _ _
    have linkValid := c.fixedValid (linkArea s) (by simp [fixedRegions])
    rw [address]
    exact c.fixed_read (r := linkArea s) (by simp [fixedRegions]) _
      (caller_region_contains_offset _ linkValid offset within)
  · have under : j + offset < 48 := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.stack_read (off := 248) (len := 48) (by change 248 + 48 ≤ 296; decide) _
      (caller_region_contains_offset _ saveValid _ under)

def stepBound (order : Nat) := initialBound + 1000 * (order - 1) + 20

structure Returned {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) (out : Cpu) : Prop where
  path : ∃ events : List Event, events.length ≤ stepBound order ∧ LinkedReplay base c.authority s events out
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  written : Prefix (byteView out.mem) (s.regs.get .rdi) order order

set_option maxRecDepth 10000 in
theorem finish_segment {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd c t) : ∃ out, Returned c out ∧ LinkedReplay base c.authority t (publicEvents exit t) out := by
  obtain ⟨_, bound, walk⟩ := r.path
  have stack := release_stack r.stack
  have memLink : t.mem.readSize .q (t.regs.get .rsp + 72#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, saved_base, savedBase, BitVec.sub_add_cancel]
    have kept := c.fixed_word walk (r := linkArea s) (by simp [fixedRegions]) 0 (by change 0 + 8 ≤ 8; decide)
    simpa [linkArea] using kept
  have actual := execute_return t 72#64 r.live (memLink.symm ▸ c.link)
  have tail := fragment_replay fragment_starts.2.2.2.2.2.2 r.pc
    (walk.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) (epilogue_data c r) actual.2.2.2.1
  let out := execute exit t
  refine ⟨out, ⟨⟨_, ?_, walk.append tail⟩, actual.2.1.trans memLink, ?_, actual.2.2.2.1, ?_, ?_⟩, tail⟩
  · simp only [List.length_append, public_length, stepBound]
    have overhead : exit.length ≤ 18 := by decide
    omega
  · change out.regs.get .rsp = _
    rw [show out.regs.get .rsp = _ from actual.1, stack, saved_base, savedBase]
    rw [show (56#64 : Val) = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · intro i
    rw [show out.regs.get (savedReg i) = _ from actual.2.2.2.2 i, stack]
    have capacity : savedOffset i + 8 ≤ 48 := by unfold savedOffset; have := i.isLt; omega
    have valid : (savedArea s).Valid := regionSlice_valid _ _ _ c.stackValid (by change 248 + 48 ≤ 296; decide)
    have agree := read64_in_region (savedArea s) valid (savedOffset i) capacity
      (m := t.mem) (n := (afterPowerFrame s).mem) (fun p held => same_cell_of_read (r.saved p held))
    change t.mem.readSize .q ((savedArea s).base + BitVec.ofNat 64 (savedOffset i)) = _
    rw [agree, saved_base, saved_power, ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i
  · rw [show out.mem = t.mem from actual.2.2.1]
    exact r.written

theorem serial {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) : ∃ out, Returned c out := by
  obtain ⟨k, lower, upper, rfl⟩ := c.validOrder
  have valid : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lower
  have large : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) upper
  obtain ⟨_, prepared⟩ := setup c lower upper
  obtain ⟨_, point⟩ := root_value c prepared
  obtain ⟨_, initial⟩ := first_value c point valid
  obtain ⟨_, loop⟩ := run_loop c initial.loop_start (by decide) (by omega) large
  obtain ⟨out, facts, _⟩ := finish_segment c loop
  exact ⟨out, facts⟩

end Crypto.Kzg.RootsOfUnity.X86_64
