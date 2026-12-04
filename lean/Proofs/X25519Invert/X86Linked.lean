import Proofs.X25519Invert.X86ExponentTable

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess address_reconstruct)
open Crypto.X86_64 (DataByte Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength fetchBytes)
open Crypto.Poly1305.X86_64 (LocalForm local_memory_effect localAccesses localAccesses_overlay CodeAuthority loaded Replay)

inductive Fetched (base : Val) (s : Cpu) (i : Instr) : Prop where
  | invert (found : fetch base s = some i)
  | multiply (found : Crypto.Poly1305.X86_64.fetch mulInstructions (base + BitVec.ofNat 64 multiplyOffset) s = some i)

private theorem Fetched.overlay {base : Val} {s : Cpu} {i : Instr} (fetched : Fetched base s i)
    {scope : BorrowScope} {m : Mem} (same : KeepsBorrowed scope s.mem.read m.read)
    (caller : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (callee : ∀ j < byteLength mulInstructions, scope.protected (base + BitVec.ofNat 64 multiplyOffset + BitVec.ofNat 64 j)) :
    Fetched base {s with mem := m} i := by
  cases fetched with
  | multiply found => exact .multiply ((Crypto.Poly1305.X86_64.fetch_agrees same callee).trans found)
  | invert found =>
    apply Fetched.invert
    unfold fetch at found ⊢
    let off := (s.rip - base).toNat
    change (decodeAt off).bind _ = _
    change (decodeAt off).bind _ = _ at found
    cases h : decodeAt off with
    | none => rw [h] at found; contradiction
    | some op =>
      obtain ⟨site⟩ := decoded_bytes h
      have size := congrArg byteLength site.partition
      have start : off = byteLength site.before := by simpa using site.address
      have bound : off + op.len ≤ byteLength instructions := by
        rw [start, ← site.size]
        simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at size ⊢
        omega
      have good : fetchBytes (fun a => UInt8.ofBitVec (m.read a)) s.rip op.len =
          fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip op.len := by
        apply congrArg List.toArray
        apply List.map_congr_left
        intro j inside
        have offset := address_reconstruct base s.rip
        have held : scope.protected (s.rip + BitVec.ofNat 64 j) := by
          rw [← offset, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact caller _ (by have := List.mem_range.mp inside; omega)
        exact congrArg UInt8.ofBitVec (same _ held)
      rw [Option.bind_some, good]
      simpa only [h, Option.bind_some] using found

inductive LinkedForm (i : Instr) : Prop where
  | localInstruction (form : LocalForm i)
  | directCall (disp : Val) (form : i = ⟨.call (.rel disp), 5⟩)
  | variableShift (form : i = shiftByCL)
  | testByte (form : i = testLowBit)
  | roundBranch (form : i = continueRound)

private theorem LinkedForm.memory_effect {i : Instr} (form : LinkedForm i) (s : Cpu) (other : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : localAccesses s i = some data)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | localInstruction localForm => exact local_memory_effect i s other data localForm live observed reads
  | directCall disp same =>
    subst i
    by_cases canonicalTarget : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live canonicalTarget,
        step_call_rel (s := {s with mem := other}) _ live canonicalTarget]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at observed
      obtain rfl := Option.some.inj observed
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [X86.step, Cpu.stopped, live, Cpu.halt, canonicalTarget, MemoryEffect.apply]

  | variableShift form =>
    subst i
    refine ⟨.none, fun _ h => h.elim, (shift_data s live).2.2.2, ?_⟩
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp [shiftByCL, X86.step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand,
        Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, MemoryEffect.apply]
  | testByte form =>
    subst i
    refine ⟨.none, fun _ h => h.elim, (test_data s live).2.2.2, ?_⟩
    simp [testLowBit, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, MemoryEffect.apply]
  | roundBranch form =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [continueRound, X86.step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, MemoryEffect.apply]
    all_goals
      by_cases taken : Cc.ge.eval s.flags = true <;>
        by_cases target : canonical (s.rip + 2#64 + 18446744073709551544#64) = true <;>
          simp [taken, target]

inductive LinkedReplay (base : Val) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay base authority s [] s
  | step {s t : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : Fetched base s i)
      (form : LinkedForm i) (observed : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedReplay base authority (X86.step i s) events t) :
      LinkedReplay base authority s ((s.rip, i, data) :: events) t

theorem of_multiply {base : Val} {authority : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay mulInstructions (base + BitVec.ofNat 64 multiplyOffset) authority s ops events t) :
    LinkedReplay base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step live (.multiply fetched) (.localInstruction form) observed grants ih

theorem LinkedReplay.append {base : Val} {authority : Authority} {s t u : Cpu}
    {a b : List Event} (one : LinkedReplay base authority s a t)
    (other : LinkedReplay base authority t b u) : LinkedReplay base authority s (a ++ b) u := by
  induction one with
  | nil => exact other
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants (ih other)

theorem LinkedReplay.keeps_code {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
    {bytes : List (Array UInt8)} {address : Val} (entry : CodeAuthority bytes address authority)
    (loadedBefore : loaded bytes address s) : loaded bytes address t := by
  induction run with
  | nil => exact loadedBefore
  | @step s t i events data live _ form observed grants _ ih =>
    apply ih
    obtain ⟨effect, touch, memory, _⟩ := form.memory_effect s s.mem data live observed (fun _ _ => rfl)
    intro j inside
    let p := address + BitVec.ofNat 64 j
    have noStore : ¬effect.touches p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := touch p hit
      have allowed := (grants.2 a present p witness).2
      exact entry.separate p (entry.code j inside).2 (by simpa [writes] using allowed)
    change UInt8.ofBitVec ((X86.step i s).mem.read p) = _
    rw [memory, effect.frame _ _ noStore]
    exact loadedBefore j inside

theorem LinkedReplay.keeps_unwritable {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
    (p : Val) (readonly : ¬authority.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i trace data live _ form observed grants _ ih =>
    obtain ⟨effect, touch, memory, _⟩ := form.memory_effect s s.mem data live observed (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 a present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)

theorem LinkedReplay.borrowed_accesses {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
    {scope : BorrowScope} (grant : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ _ allowed _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact authorized_event grant (fun p hit => (allowed.1 p hit).2)
        (fun a member p hit => (allowed.2 a member p hit).2)
    · exact ih e later

inductive LinkedSchedule (base : Val) (authority : Authority)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : LinkedSchedule base authority env tick s [] s
  | step {tick : Nat} {s t : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : Fetched base {s with mem := env.memory tick s} i)
      (form : LinkedForm i) (observed : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : LinkedSchedule base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t) :
      LinkedSchedule base authority env tick s ((s.rip, i, data) :: events) t

theorem LinkedReplay.scheduled {base : Val} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay base authority s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (callerHeld : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (calleeHeld : ∀ j < byteLength mulInstructions,
      scope.protected (base + BitVec.ofNat 64 multiplyOffset + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i events data live fetched form observed grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a location p h => (grants.2 a location p h).2)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := form.memory_effect s incoming data live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := fetched.overlay before callerHeld calleeHeld
    have observed' : localAccesses current i = some data := by rw [localAccesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change LinkedSchedule base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.X25519.Invert.X86_64
