import Proofs.BlsFpPow.X86StandardScanStart
import Proofs.BlsFpPow.X86SelectDigit


namespace Crypto.BlsFpPow.X86_64.Standard

open Crypto.BlsFpPow.X86_64 (localStack movingCopy leadingPointers leading_pointers digit_pointer_grants)
open Crypto.BlsFpPow.X86_64.Standard.StandardCall (OutsideFrame read_words_eq)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.BlsFpNeg (Words)

set_option maxRecDepth 17000 in
theorem leading_pointer_site (accelerated : Bool) : checkedFragment accelerated 319 leadingPointers = true := by
  cases accelerated <;> decide +kernel

set_option maxRecDepth 17000 in
theorem leading_copy_site (accelerated : Bool) : checkedFragment accelerated 336 (movingCopy 6) = true := by
  cases accelerated <;> decide +kernel

def skipRounds : Instr := ⟨.jmp (.rel 332#64), 5⟩

set_option maxRecDepth 17000 in
theorem skip_site (accelerated : Bool) : checkedFragment accelerated 314 [skipRounds] = true := by cases accelerated <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem skip_rounds {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (frame : TableFrame c s) (pc : s.rip = base + BitVec.ofNat 64 314)
    (image : loaded (instructions accelerated) base s) :
    WrapperReplay accelerated base c.authority s (publicEvents [skipRounds] s) (step skipRounds s) ∧
      (step skipRounds s).rip = base + 651#64 ∧ TableFrame c (step skipRounds s) ∧ (step skipRounds s).mem = s.mem := by
  have address : s.rip + 5#64 + 332#64 = base + BitVec.ofNat 64 651 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have target := address.symm ▸ (c.wrapperRights.code 651 (by cases accelerated <;> decide +kernel)).1
  have effect : step skipRounds s = {s with rip := base + 651#64} := by
    rw [skipRounds, step_jmp_rel _ frame.active target, address]
  have live : (step skipRounds s).ms = none := (congrArg Cpu.ms effect).trans frame.active
  have grants : DataGrants c.authority [skipRounds] s := ⟨⟨[], rfl, by simp⟩, trivial⟩
  refine ⟨replay_fragment_events (skip_site accelerated) pc image c.wrapperRights grants live, congrArg Cpu.rip effect, ?_, ?_⟩
  · rw [effect]
    exact ⟨frame.stack, frame.active, frame.output, frame.exponent, frame.external, frame.saved⟩
  · rw [effect]

def zeroOutput (accelerated : Bool) (s : Cpu) : Cpu := step skipRounds (execute staticCopy (execute (onePointers accelerated 257 0) s))

def zeroEvents (accelerated : Bool) (s : Cpu) : List Event :=
  let mid := execute (onePointers accelerated 257 0) s
  (publicEvents (onePointers accelerated 257 0) s ++ publicEvents staticCopy mid) ++
    publicEvents [skipRounds] (execute staticCopy mid)

theorem zero_accumulator_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (s : Cpu)
    (frame : TableFrame c s) (pc : s.rip = base + BitVec.ofNat 64 257)
    (code : loaded (instructions accelerated) base s) :
    WrapperReplay accelerated base c.authority s (zeroEvents accelerated s) (zeroOutput accelerated s) ∧ (zeroOutput accelerated s).rip = base + 651#64 ∧
      TableFrame c (zeroOutput accelerated s) ∧ (slotWords c.cpu (zeroOutput accelerated s) 0).value = montgomeryOne := by
  let mid := execute (onePointers accelerated 257 0) s
  let copied := execute staticCopy mid
  have setup : CopyPointers s mid (oneArea accelerated base).base (s.regs.get .rsp + 0#64) 11 :=
    one_pointer_effect s accelerated base 257 0 frame.active pc
  have next : mid.rip = base + BitVec.ofNat 64 268 := by rw [setup.pc, pc, BitVec.add_assoc]; rfl
  have dst : mid.regs.get .rdx = (slot c.cpu 0).base := by
    rw [setup.destination, frame.stack, slot_address]
    rfl
  have pointers := replay_fragment_events (seed_copy_sites accelerated).2.2.2.2.1 pc code c.wrapperRights
    (one_pointer_grants accelerated c.authority s 257 0) setup.active
  have separate : (oneArea accelerated base).Disjoint (slot c.cpu 0) :=
    fun p h => c.stackOne p ⟨slot_in_frame c 0 h.2, h.1⟩
  obtain ⟨copying, copy⟩ := copy_static_region_exact (seed_copy_sites accelerated).2.2.2.2.2 next
    (pointers.keeps_code c.wrapperRights code) c.wrapperRights
    (oneArea accelerated base) (slot c.cpu 0) rfl rfl c.one.extent (slot_valid c 0) separate
    c.one.read (fun p h => c.stackWrite p (slot_in_frame c 0 h)) setup.active setup.source dst
  have ready : copied.rip = base + BitVec.ofNat 64 314 := by rw [copy.pc, next, BitVec.add_assoc]; rfl
  have afterPointers : OutsideFrame c.cpu mid.mem := by rw [setup.memory]; exact frame.external
  have sameWord (reg : GPR) (ar : reg ≠ .rax) (cr : reg ≠ .rcx) (dr : reg ≠ .rdx) :
      copied.regs.get reg = s.regs.get reg :=
    (copy.preserved reg ar cr dr).trans (setup.other reg cr dr)
  have sameCopy : Seeded mid copied (oneArea accelerated base) (slot c.cpu 0) 46#64 :=
    ⟨copy.memory, copy.active, copy.pc, copy.preserved⟩
  have afterCopy : TableFrame c copied := ⟨(sameWord _ (by decide) (by decide) (by decide)).trans frame.stack,
    copy.active, (sameWord _ (by decide) (by decide) (by decide)).trans frame.output,
    (sameWord _ (by decide) (by decide) (by decide)).trans frame.exponent, seed_outside c sameCopy afterPointers,
    seed_preserves_saved c sameCopy rfl (slot_valid c 0) (slot_saved_separate c 0) (by rw [setup.memory]; exact frame.saved)⟩
  have value := (seed_writes sameCopy).trans
    (read_words_eq (afterPointers.on c.stackOne) c.one.extent (by change 48 ≤ 48; decide))
  have prior := pointers.append copying
  obtain ⟨jump, dest, finished, savedMemory⟩ := skip_rounds c afterCopy ready (prior.keeps_code c.wrapperRights code)
  refine ⟨prior.append jump, dest, finished, ?_⟩
  change (Crypto.BlsFpMul.X86_64.readLimbs (step skipRounds copied).mem (slot c.cpu 0).base).value = _
  rw [savedMemory, value]
  exact c.oneMatch

theorem zero_accumulator {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (s : Cpu)
    (frame : TableFrame c s) (pc : s.rip = base + BitVec.ofNat 64 257)
    (code : loaded (instructions accelerated) base s) :
    ∃ out events, WrapperReplay accelerated base c.authority s events out ∧ out.rip = base + 651#64 ∧
      TableFrame c out ∧ (slotWords c.cpu out 0).value = montgomeryOne := by
  obtain ⟨run, effect⟩ := zero_accumulator_exact c s frame pc code
  exact ⟨_, _, run, effect⟩

structure Accumulator {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (s : Cpu) (power : Nat) : Prop where
  frame : TableFrame c s
  value : (slotWords c.cpu s 0).value = tableValue c power
  entries : ∀ i : Fin 16, 0 < i.val → (slotWords c.cpu s (digitSlot i)).value = tableValue c i.val

def leadingOutput (s : Cpu) : Cpu := execute (movingCopy 6) (execute leadingPointers s)

def leadingEvents (s : Cpu) : List Event :=
  publicEvents leadingPointers s ++ publicEvents (movingCopy 6) (execute leadingPointers s)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem leading_accumulator_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (s : Cpu) (i : Fin 16)
    (frame : TableFrame c s) (pc : s.rip = base + BitVec.ofNat 64 319)
    (digit : s.regs.get .rax = BitVec.ofNat 64 i.val) (code : loaded (instructions accelerated) base s)
    (entries : ∀ j : Fin 16, (slotWords c.cpu s (digitSlot j)).value = tableValue c j.val) :
    WrapperReplay accelerated base c.authority s (leadingEvents s) (leadingOutput s) ∧ (leadingOutput s).rip = base + 420#64 ∧
      Accumulator c (leadingOutput s) i.val ∧ (leadingOutput s).regs.get .r12 = s.regs.get .r12 := by
  let mid := execute leadingPointers s
  let out := execute (movingCopy 6) mid
  have setup := leading_pointers s i frame.active digit
  have next : mid.rip = base + BitVec.ofNat 64 336 := by rw [setup.pc, pc, BitVec.add_assoc]; rfl
  have src : mid.regs.get .rcx = (slot c.cpu (digitSlot i)).base := by rw [setup.source, frame.stack, digit_slot]
  have dst : mid.regs.get .rdx = (slot c.cpu 0).base := by
    rw [setup.destination, frame.stack, slot_address, show BitVec.ofNat 64 (48 * (0 : Slot).val) = 0#64 from rfl,
      BitVec.add_zero]
  have pointers := replay_fragment_events (leading_pointer_site accelerated) pc code c.wrapperRights
    (digit_pointer_grants c.authority s).1 setup.active
  have apart (j : Fin 16) : (slot c.cpu 0).Disjoint (slot c.cpu (digitSlot j)) :=
    slot_separate c 0 (digitSlot j) (by change 0 < j.val + 1; omega)
  have separate : (slot c.cpu (digitSlot i)).Disjoint (slot c.cpu 0) :=
    fun p h => apart i p ⟨h.2, h.1⟩
  obtain ⟨copying, copied⟩ := copy_moving_region_exact (leading_copy_site accelerated) next
    (pointers.keeps_code c.wrapperRights code) c.wrapperRights
    (slot c.cpu (digitSlot i)) (slot c.cpu 0) rfl rfl (slot_valid c _) (slot_valid c 0) separate
    (fun p h => c.stackRead p (slot_in_frame c _ h)) (fun p h => c.stackWrite p (slot_in_frame c 0 h))
    setup.active src dst
  have seed : Seeded mid out (slot c.cpu (digitSlot i)) (slot c.cpu 0) 84#64 :=
    ⟨copied.memory, copied.active, copied.pc, copied.preserved⟩
  have kept (r : GPR) (ar : r ≠ .rax) (tr : r ≠ .r13) (cr : r ≠ .rcx) (dr : r ≠ .rdx) :
      out.regs.get r = s.regs.get r :=
    (seed.held r ar cr dr).trans (setup.other r (Ne.symm ar) (Ne.symm tr) (Ne.symm cr) (Ne.symm dr))
  have outside : OutsideFrame c.cpu mid.mem := by rw [setup.memory]; exact frame.external
  have environment : TableFrame c out := ⟨(kept _ (by decide) (by decide) (by decide) (by decide)).trans frame.stack,
    seed.active, (kept _ (by decide) (by decide) (by decide) (by decide)).trans frame.output,
    (kept _ (by decide) (by decide) (by decide) (by decide)).trans frame.exponent, seed_outside c seed outside,
    seed_preserves_saved c seed rfl (slot_valid c 0) (slot_saved_separate c 0) (by rw [setup.memory]; exact frame.saved)⟩
  have value : (slotWords c.cpu out 0).value = tableValue c i.val := by
    change (Crypto.BlsFpMul.X86_64.readLimbs out.mem (slot c.cpu 0).base).value = _
    rw [seed_writes seed, setup.memory]
    exact entries i
  refine ⟨pointers.append copying, ?_, ⟨environment, value, ?_⟩,
    kept .r12 (by decide) (by decide) (by decide) (by decide)⟩
  · change out.rip = _
    rw [copied.pc, next, BitVec.add_assoc]
    rfl
  · intro j _
    change (slotWords c.cpu out (digitSlot j)).value = _
    rw [seed_saved_slot c seed (apart j)]
    change (Crypto.BlsFpMul.X86_64.readLimbs mid.mem (slot c.cpu (digitSlot j)).base).value = _
    rw [setup.memory]
    exact entries j

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem leading_accumulator {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (s : Cpu) (i : Fin 16)
    (frame : TableFrame c s) (pc : s.rip = base + BitVec.ofNat 64 319)
    (digit : s.regs.get .rax = BitVec.ofNat 64 i.val) (code : loaded (instructions accelerated) base s)
    (entries : ∀ j : Fin 16, (slotWords c.cpu s (digitSlot j)).value = tableValue c j.val) :
    ∃ out events, WrapperReplay accelerated base c.authority s events out ∧ out.rip = base + 420#64 ∧
      Accumulator c out i.val ∧ out.regs.get .r12 = s.regs.get .r12 := by
  obtain ⟨run, effect⟩ := leading_accumulator_exact c s i frame pc digit code entries
  exact ⟨_, _, run, effect⟩

end Crypto.BlsFpPow.X86_64.Standard
