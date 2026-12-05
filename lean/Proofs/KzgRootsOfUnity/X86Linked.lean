import Proofs.KzgRootsOfUnity.X86Prelude
import Proofs.KzgFrInverse.X86Linked
import Proofs.KzgFrFromU64.X86Linked

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess address_reconstruct)
open Crypto.X86_64 (DataByte Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength fetchBytes)
open Crypto.Poly1305.X86_64 (LocalForm local_memory_effect localAccesses localAccesses_overlay CodeAuthority loaded Replay)

open Crypto.X25519.Invert.X86_64 (shiftByCL testLowBit shift_data test_data)
open Crypto.Keccak256 (instructionAt DecodedBytes decodedBytes)

inductive Wrapper where
  | roots | generator | inverse | power
  deriving DecidableEq

def Wrapper.bytes : Wrapper → List (Array UInt8)
  | .roots => x86Instructions
  | .generator => Crypto.Kzg.FrFromU64.x86Instructions
  | .inverse => Crypto.Kzg.FrInverse.x86InverseInstructions
  | .power => Crypto.Kzg.FrInverse.x86PowerInstructions

def powerAnchor (base : Val) : Val := powerBase base - BitVec.ofInt 64 Crypto.Kzg.FrInverse.x86PowerDelta

def Wrapper.address (r : Wrapper) (base : Val) : Val :=
  match r with
  | .roots => base
  | .generator => fromU64Base base
  | .inverse => powerAnchor base
  | .power => powerBase base

def Wrapper.decodeChunk (r : Wrapper) : Array UInt8 → Option Instr :=
  match r with
  | .roots => Crypto.Kzg.RootsOfUnity.X86_64.decodeChunk
  | .generator => Crypto.X25519.Add.X86_64.decodeChunk
  | .inverse | .power => Crypto.Kzg.FrInverse.X86_64.decodeChunk

def Wrapper.decode (r : Wrapper) (off : Nat) : Option Instr :=
  instructionAt (Crypto.Keccak256.decodeSequence r.decodeChunk Instr.len (byteLength r.bytes) 0 r.bytes) off

def Wrapper.fetch (r : Wrapper) (base : Val) (s : Cpu) : Option Instr := do
  let op ← r.decode (s.rip - r.address base).toNat
  r.decodeChunk (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip op.len)

theorem Wrapper.decoded_bytes {r : Wrapper} {off : Nat} {op : Instr}
    (found : r.decode off = some op) : Nonempty (DecodedBytes r.decodeChunk Instr.len r.bytes 0 off op) := by
  unfold Wrapper.decode instructionAt at found
  obtain ⟨sites, scanned, selected⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, hit, exactOp⟩ := Option.bind_eq_some_iff.mp selected
  have equal : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some hit) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some hit
  rw [equal] at present
  exact decodedBytes scanned present

theorem Wrapper.fetch_loaded {r : Wrapper} {base : Val} {s : Cpu} {off : Nat} {op : Instr}
    (code : loaded r.bytes (r.address base) s) (pc : s.rip = r.address base + BitVec.ofNat 64 off)
    (fit : off < 2 ^ 64) (found : r.decode off = some op) : r.fetch base s = some op := by
  have offExact : (s.rip - r.address base).toNat = off := by
    rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  unfold Wrapper.fetch
  rw [offExact, found, pc]
  obtain ⟨site⟩ := r.decoded_bytes found
  exact site.fetch_code code

abbrev multiplyAddress (base : Val) := multiplyBase base
abbrev mulInstructions := Crypto.Kzg.FrMul.x86Instructions

inductive Fetched (base : Val) (s : Cpu) (i : Instr) : Prop where
  | wrapper (r : Wrapper) (found : r.fetch base s = some i)
  | multiply (found : Crypto.Kzg.FrMul.X86_64.fetch (multiplyAddress base) s = some i)

private theorem Fetched.overlay {base : Val} {s : Cpu} {i : Instr} (fetched : Fetched base s i)
    {scope : BorrowScope} {m : Mem} (same : KeepsBorrowed scope s.mem.read m.read)
    (caller : ∀ (r : Wrapper) j, j < byteLength r.bytes → scope.protected (r.address base + BitVec.ofNat 64 j))
    (callee : ∀ j < byteLength mulInstructions, scope.protected (multiplyAddress base + BitVec.ofNat 64 j)) :
    Fetched base {s with mem := m} i := by
  cases fetched with
  | multiply found => exact .multiply ((Crypto.Kzg.FrMul.X86_64.fetch_agrees same callee).trans found)
  | wrapper r found =>
    apply Fetched.wrapper r
    unfold Wrapper.fetch at found ⊢
    let off := (s.rip - r.address base).toNat
    change (r.decode off).bind _ = _
    change (r.decode off).bind _ = _ at found
    cases h : r.decode off with
    | none => rw [h] at found; contradiction
    | some op =>
      obtain ⟨site⟩ := r.decoded_bytes h
      have size := congrArg byteLength site.partition
      have start : off = byteLength site.before := by simpa using site.address
      have bound : off + op.len ≤ byteLength r.bytes := by
        rw [start, ← site.size]
        simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at size ⊢
        omega
      have good : fetchBytes (fun a => UInt8.ofBitVec (m.read a)) s.rip op.len =
          fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip op.len := by
        apply congrArg List.toArray
        apply List.map_congr_left
        intro j inside
        have offset := address_reconstruct (r.address base) s.rip
        have held : scope.protected (s.rip + BitVec.ofNat 64 j) := by
          rw [← offset, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact caller r _ (by have := List.mem_range.mp inside; omega)
        exact congrArg UInt8.ofBitVec (same _ held)
      rw [Option.bind_some, good]
      simpa only [h, Option.bind_some] using found

inductive RootPure : Instr → Prop where
  | scan : RootPure bsr
  | window (destination source : GPR) : RootPure (shrd destination source)
  | top : RootPure shrTop
  | scale : RootPure ⟨.shift .shl .q (.reg .rdi) (.imm8 5), 4⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem RootPure.overlay {i : Instr} (form : RootPure i) (s : Cpu) (other : Mem)
    (live : s.ms = none) : (X86.step i s).mem = s.mem ∧
      X86.step i {s with mem := other} = {X86.step i s with mem := other} := by
  cases form with
  | scan =>
    simp (config := {decide := true}) [bsr, X86.step, bitcntEncodable, Cpu.stopped, live, Cpu.readOperand,
      Cpu.getReg, Value.trunc_q, bitScanStep, Cpu.undefBit, Cpu.undefVal, Cpu.setFlags, Cpu.setReg,
      Cpu.setRip, Value.writeView_q, Value.isZero]
    split <;> exact ⟨rfl, rfl⟩
  | window d src =>
    have wide : ¬64 < Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) := by
      change ¬64 < (((Value.trunc .b (s.regs.get .rcx)).setWidth 8).toNat % 64)
      omega
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp (config := {decide := true}) [shrd, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Operand.isImm, dshiftEncodable, dshiftMemUndefined, Cpu.readOperand, Cpu.getReg, zero, wide,
        Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView]
  | top =>
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp (config := {decide := true}) [shrTop, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
        Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, zero]

  | scale =>
    simp (config := {decide := true}) [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView]

inductive LinkedForm (s : Cpu) (i : Instr) (data : List DataAccess) : Prop where
  | pure (form : RootPure i) (empty : data = [])
  | generator (form : Crypto.BlsFpNeg.X86_64.LocalForm i)
      (observed : Crypto.BlsFpNeg.X86_64.localAccesses s i = some data)
  | localInstruction (form : LocalForm i) (observed : localAccesses s i = some data)
  | multiplication (form : Crypto.Kzg.FrMul.X86_64.LocalForm i)
      (observed : Crypto.Kzg.FrMul.X86_64.dataAccesses s i = some data)
  | directCall (disp : Val) (form : i = ⟨.call (.rel disp), 5⟩) (observed : localAccesses s i = some data)
  | variableShift (form : i = shiftByCL) (observed : localAccesses s i = some data)
  | testByte (form : i = testLowBit) (observed : localAccesses s i = some data)
  | branch (cc : Cc) (disp : Val) (form : i = ⟨.jcc cc disp, 2⟩) (observed : localAccesses s i = some data)
  | jump (disp : Val) (form : i = ⟨.jmp (.rel disp), 2⟩) (observed : localAccesses s i = some data)

theorem LinkedForm.overlay {s : Cpu} {i : Instr} {data : List DataAccess} (form : LinkedForm s i data)
    (m : Mem) : LinkedForm {s with mem := m} i data := by
  cases form with
  | pure form empty => exact .pure form empty
  | generator shape observed =>
    exact .generator shape ((Crypto.BlsFpNeg.X86_64.localAccesses_overlay s m i).trans observed)
  | localInstruction form observed => exact .localInstruction form ((localAccesses_overlay s m i).trans observed)
  | multiplication form observed =>
    exact .multiplication form ((Crypto.Kzg.FrMul.X86_64.local_accesses_overlay s m i).trans observed)
  | directCall disp form observed => exact .directCall disp form ((localAccesses_overlay s m i).trans observed)
  | variableShift form observed => exact .variableShift form ((localAccesses_overlay s m i).trans observed)
  | testByte form observed => exact .testByte form ((localAccesses_overlay s m i).trans observed)
  | branch cc disp form observed => exact .branch cc disp form ((localAccesses_overlay s m i).trans observed)
  | jump disp form observed => exact .jump disp form ((localAccesses_overlay s m i).trans observed)

private theorem LinkedForm.memory_effect {i : Instr} {s : Cpu} {data : List DataAccess}
    (form : LinkedForm s i data) (other : Mem) (live : s.ms = none)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | pure form empty =>
    obtain ⟨memory, effect⟩ := form.overlay s other live
    exact ⟨.none, fun _ h => h.elim, memory, effect⟩
  | generator shape observed =>
    exact Crypto.BlsFpNeg.X86_64.local_memory_effect i s other data shape live observed reads
  | localInstruction localForm observed => exact local_memory_effect i s other data localForm live observed reads
  | multiplication checked observed =>
    exact Crypto.Kzg.FrMul.X86_64.memory_effect i s other data checked live observed reads
  | directCall disp same observed =>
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

  | variableShift form _ =>
    subst i
    refine ⟨.none, fun _ h => h.elim, (shift_data s live).2.2.2, ?_⟩
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp [shiftByCL, X86.step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand,
        Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, MemoryEffect.apply]
  | testByte form _ =>
    subst i
    refine ⟨.none, fun _ h => h.elim, (test_data s live).2.2.2, ?_⟩
    simp [testLowBit, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, MemoryEffect.apply]
  | branch cc disp same _ =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, MemoryEffect.apply]
    all_goals
      by_cases taken : cc.eval s.flags = true <;>
      simp [taken, Cpu.setRip, Cpu.halt, Cpu.setRipChecked]
      split <;> rfl
  | jump disp same _ =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, MemoryEffect.apply]
    all_goals split <;> rfl

inductive LinkedReplay (base : Val) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay base authority s [] s
  | step {s t : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : Fetched base s i)
      (form : LinkedForm s i data) (grants : PermittedAccesses authority s i data)
      (later : LinkedReplay base authority (X86.step i s) events t) :
      LinkedReplay base authority s ((s.rip, i, data) :: events) t

theorem of_multiply {base : Val} {authority : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Crypto.Kzg.FrMul.X86_64.Replay (multiplyAddress base) authority s ops events t) :
    LinkedReplay base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step live (.multiply fetched) (.multiplication form observed) grants ih

theorem LinkedReplay.append {base : Val} {authority : Authority} {s t u : Cpu}
    {a b : List Event} (one : LinkedReplay base authority s a t)
    (other : LinkedReplay base authority t b u) : LinkedReplay base authority s (a ++ b) u := by
  induction one with
  | nil => exact other
  | step live fetched form grants _ ih => exact .step live fetched form grants (ih other)

theorem LinkedReplay.keeps_code {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
    {bytes : List (Array UInt8)} {address : Val} (entry : CodeAuthority bytes address authority)
    (loadedBefore : loaded bytes address s) : loaded bytes address t := by
  induction run with
  | nil => exact loadedBefore
  | @step s t i events data live _ form grants _ ih =>
    apply ih
    obtain ⟨effect, touch, memory, _⟩ := form.memory_effect s.mem live (fun _ _ => rfl)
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
  | @step s t i trace data live _ form grants _ ih =>
    obtain ⟨effect, touch, memory, _⟩ := form.memory_effect s.mem live (fun _ _ => rfl)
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
  | step _ _ _ allowed _ ih =>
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
      (form : LinkedForm s i data) (grants : PermittedAccesses authority s i data)
      (later : LinkedSchedule base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t) :
      LinkedSchedule base authority env tick s ((s.rip, i, data) :: events) t

theorem LinkedReplay.scheduled {base : Val} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay base authority s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (callerHeld : ∀ (r : Wrapper) j, j < byteLength r.bytes → scope.protected (r.address base + BitVec.ofNat 64 j))
    (calleeHeld : ∀ j < byteLength mulInstructions,
      scope.protected (multiplyAddress base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i events data live fetched form grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a location p h => (grants.2 a location p h).2)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := form.memory_effect incoming live read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := fetched.overlay before callerHeld calleeHeld
    refine ⟨out, .step live atSite (form.overlay m) grants ?_, preserved⟩
    change LinkedSchedule base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

theorem power_placed (base : Val) :
    Crypto.Kzg.FrInverse.X86_64.powerBase (powerAnchor base) = powerBase base := BitVec.sub_add_cancel _ _

theorem multiply_placed (base : Val) :
    Crypto.Kzg.FrInverse.X86_64.productBase (powerAnchor base) = multiplyBase base := by
  rw [Crypto.Kzg.FrInverse.X86_64.productBase, power_placed, powerBase, multiplyBase, BitVec.add_assoc]
  rfl

theorem generator_multiply_placed (base : Val) :
    Crypto.Kzg.FrFromU64.X86_64.multiplyBase (fromU64Base base) = multiplyBase base := by
  rw [Crypto.Kzg.FrFromU64.X86_64.multiplyBase, fromU64Base, multiplyBase, BitVec.add_assoc]
  rfl

private theorem power_fetch {base : Val} {s : Cpu} {i : Instr}
    (fetch : Crypto.Kzg.FrInverse.X86_64.Fetched (powerAnchor base) s i) : Fetched base s i := by
  cases fetch with
  | multiply loaded =>
    exact .multiply (by simpa only [Crypto.Kzg.FrInverse.X86_64.multiplyAddress, multiply_placed] using loaded)
  | wrapper r found =>
    cases r
    · exact .wrapper .inverse found
    · apply Fetched.wrapper .power
      change
        ((Wrapper.power.decode (s.rip - powerBase base).toNat).bind
          (fun op => Crypto.Kzg.FrInverse.X86_64.decodeChunk
            (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip op.len))) = _
      simpa only [Crypto.Kzg.FrInverse.X86_64.Wrapper.fetch,
        Crypto.Kzg.FrInverse.X86_64.Wrapper.address, power_placed] using found

private theorem power_form {s : Cpu} {i : Instr} {data : List DataAccess}
    (form : Crypto.Kzg.FrInverse.X86_64.LinkedForm s i data) : LinkedForm s i data := by
  cases form with
  | localInstruction shape observed => exact .localInstruction shape observed
  | multiplication shape observed => exact .multiplication shape observed
  | directCall disp shape observed => exact .directCall disp shape observed
  | variableShift shape observed => exact .variableShift shape observed
  | testByte shape observed => exact .testByte shape observed
  | branch cc disp shape observed => exact .branch cc disp shape observed
  | jump disp shape observed => exact .jump disp shape observed

theorem of_power {base : Val} {authority : Authority} {s t : Cpu} {events : List Event}
    (run : Crypto.Kzg.FrInverse.X86_64.LinkedReplay (powerAnchor base) authority s events t) :
    LinkedReplay base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form rights _ later => exact .step live (power_fetch fetched) (power_form form) rights later

theorem of_generator {base : Val} {authority : Authority} {s t : Cpu} {events : List Event}
    (run : Crypto.Kzg.FrFromU64.X86_64.LinkedReplay (fromU64Base base) authority s events t) :
    LinkedReplay base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants rest ih =>
    cases form with
    | wrapper shape => exact .step live (.wrapper .generator fetched) (.generator shape observed) grants ih
    | multiply shape =>
      have placed := generator_multiply_placed base
      exact .step live (.multiply (by simpa only [Crypto.Kzg.FrFromU64.X86_64.Image.address, placed] using fetched))
        (.multiplication shape observed) grants ih
    | directCall disp shape =>
      subst_vars
      exact .step live (.wrapper .generator fetched) (.directCall disp rfl observed) grants ih

end Crypto.Kzg.RootsOfUnity.X86_64
