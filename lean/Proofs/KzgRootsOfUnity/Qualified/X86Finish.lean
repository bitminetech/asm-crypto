import Proofs.KzgRootsOfUnity.Qualified.X86Start

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg platformState)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted restore_grants)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.Kzg.FrInverse.X86_64 (execute_return)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read read64_in_region cleared status_facts)
open Crypto.HMACSHA256.X86_64 (return_run restored_status returnCode returnSlots release_step releaseFrame popInstruction)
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

private theorem return_grants {a : Authority} (bottom : Val) (off : Nat) (s : Cpu) (frame : Val)
    (live : s.ms = none) (stack : s.regs.get .rsp + frame = bottom + BitVec.ofNat 64 off)
    (aligned : off % 8 = 0)
    (rights : ∀ j, off ≤ j → j % 8 = 0 → j + 8 ≤ off + 56 →
      DataPermitted a ⟨false, bottom + BitVec.ofNat 64 j, 8⟩) :
    Crypto.Poly1305.X86_64.DataGrants a (returnCode frame 4) s := by
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  change Crypto.Poly1305.X86_64.DataGrants a (returnSlots.map popInstruction ++ [returnInstr])
    (step ⟨.bin .add .q (.reg .rsp) (.imm frame), 4⟩ s)
  rw [release_step s frame 4 live]
  have atFrame : (releaseFrame s frame 4).regs.get .rsp = bottom + BitVec.ofNat 64 off := by
    simpa only [releaseFrame, Regs.get_set_same] using stack
  exact restore_grants returnSlots bottom off _ live atFrame (by decide) aligned rights

private theorem epilogue_data {base : Val} {s t : Cpu} {order : Nat} (c : ScopedInvocation base s order)
    (r : LoopEnd c t) : DataGrants c.authority exit t := by
  have saveValid : (savedArea s).Valid := regionSlice_valid _ _ _ c.stackValid (by change 280 + 48 ≤ 328; decide)
  have zero : exit = Crypto.Kzg.FrPow.X86_64.statusZero :: returnCode 72#64 4 := rfl
  rw [zero]
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  change DataGrants c.authority (returnCode 72#64 4) (cleared t)
  have facts := status_facts t r.live
  apply regular_grants
  apply return_grants (savedArea s).base 0 (cleared t) 72#64 facts.1
    (by rw [facts.2.1]; simpa using release_stack r.stack) (by decide)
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
    exact c.stack_read (off := 280) (len := 48) (by change 280 + 48 ≤ 328; decide) _
      (caller_region_contains_offset _ saveValid _ under)

def stepBound (order : Nat) : Nat := initialBound + 1000 * (order - 1) + 20

structure Returned {base : Val} {s : Cpu} {order : Nat} (c : ScopedInvocation base s order) (out : Cpu) : Prop where
  path : ∃ events : List Event, events.length ≤ stepBound order ∧ LinkedReplay base c.authority s events out
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  written : Prefix (byteView out.mem) (s.regs.get .rsi) order order

set_option maxRecDepth 10000 in
theorem finish_segment {base : Val} {s t : Cpu} {order : Nat} (c : ScopedInvocation base s order)
    (r : LoopEnd c t) : ∃ out, Returned c out ∧ LinkedReplay base c.authority t (publicEvents exit t) out := by
  obtain ⟨_, loopBound, walk⟩ := r.path
  have stack := release_stack r.stack
  have memLink : t.mem.readSize .q (t.regs.get .rsp + 72#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, saved_base, savedBase, BitVec.sub_add_cancel]
    have kept := c.fixed_word walk (r := linkArea s) (by simp [fixedRegions]) 0 (by change 0 + 8 ≤ 8; decide)
    simpa [linkArea] using kept
  have facts := status_facts t r.live
  have clearedLink : (cleared t).mem.readSize .q ((cleared t).regs.get .rsp + 72#64 + 48#64) =
      s.mem.readSize .q (s.regs.get .rsp) := by rw [facts.2.1, facts.2.2.1]; exact memLink
  have actual := execute_return (cleared t) 72#64 facts.1 (clearedLink.symm ▸ c.link)
  have checked : Wrapper.roots.checkFragment 0xc7 exit = true := by decide +kernel
  let out := execute exit t
  have effect : out = execute (returnCode 72#64 4) (cleared t) := rfl
  have live : out.ms = none := by rw [effect]; exact actual.2.2.2.1
  have tail := fragment_replay checked r.pc
    (walk.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) (epilogue_data c r) live
  refine ⟨out, ⟨⟨_, by simp only [List.length_append, public_length, stepBound]; have len : exit.length ≤ 18 := (by decide); omega, walk.append tail⟩, ?_, ?_, live, ?_, ?_, ?_⟩, tail⟩
  · rw [effect]; exact actual.2.1.trans clearedLink
  · change out.regs.get .rsp = _
    rw [effect, actual.1, facts.2.1, stack, saved_base, savedBase]
    rw [show (56#64 : Val) = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [effect]
    have executed := return_run (cleared t) 72#64 4 facts.1 (clearedLink.symm ▸ c.link)
    exact (congrArg (fun q : Cpu => q.regs.get .rax) executed).trans
      ((restored_status (cleared t) 72#64 4).trans facts.2.2.2)
  · intro i
    rw [effect, actual.2.2.2.2 i, facts.2.1, facts.2.2.1, stack]
    have capacity : savedOffset i + 8 ≤ 48 := by unfold savedOffset; have := i.isLt; omega
    have valid : (savedArea s).Valid := regionSlice_valid _ _ _ c.stackValid (by change 280 + 48 ≤ 328; decide)
    have agree := read64_in_region (savedArea s) valid (savedOffset i) capacity
      (m := t.mem) (n := (afterRootFrame s).mem) (fun p held => same_cell_of_read (r.saves p held))
    change t.mem.readSize .q ((savedArea s).base + BitVec.ofNat 64 (savedOffset i)) = _
    have memory : (afterRootFrame s).mem = (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem := by
      simp only [afterRootFrame, Crypto.HMACSHA256.X86_64.enteredFrame,
        Crypto.HMACSHA256.X86_64.reserveFrame]
    rw [agree, saved_base, memory]
    exact frame_saved_word .entry s i
  · rw [effect, actual.2.2.1, facts.2.2.1]
    exact r.written

theorem serial {base : Val} {s : Cpu} {order : Nat} (c : ScopedInvocation base s order) : ∃ out, Returned c out := by
  obtain ⟨k, lower, upper, rfl⟩ := c.validOrder
  have valid : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lower
  have large : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) upper
  obtain ⟨_, initial⟩ := start_loop c
  obtain ⟨_, loop⟩ := run_loop c initial (by decide) (by omega) large
  obtain ⟨out, facts, _⟩ := finish_segment c loop
  exact ⟨out, facts⟩

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
