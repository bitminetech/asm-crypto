import Proofs.Ed25519FePow.X86FreshReturn

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset bv_add_sub_add_left caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.X86_64 (Event savedReg)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open EthLib.Base.ByteOrder (ofLE)

def loopDone (base : Val) (s : Cpu) := iterate base (entered s) 255
def serial (base : Val) (s : Cpu) := returned (emitted (loopDone base s))

structure SerialResult {base : Val} (c : Call base) (t : Cpu) : Prop where
  path : Path base c.auth c.cpu t
  live : t.ms = none
  pc : t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  status : t.regs.get .rax = 0#64
  callee : ∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  value : fieldAt t (outputArea c.cpu).base =
    foldedReference (fieldAt c.cpu (inputArea c.cpu).base) (fieldAt c.cpu (exponentArea c.cpu).base)
  frame : ∀ p : Val, ¬(borrowScope base c.cpu).exclusive p → t.mem.read p = c.cpu.mem.read p

private theorem save_distances {base : Val} (c : Call base) (i : Fin 6) (j : Nat) (fits : j < 8) :
    let p := savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j
    32 ≤ (p - localStack c.cpu).toNat ∧
    32 ≤ (p - (localStack c.cpu + 32#64)).toNat ∧
    32 ≤ (p - (localStack c.cpu + 64#64)).toNat ∧
    80 ≤ (p - (localStack c.cpu - 80#64)).toNat ∧
    (stackArea c.cpu).Contains p := by
  have saved : savedBase c.cpu = (stackArea c.cpu).base + BitVec.ofNat 64 184 := by
    rw [stackAddress 184 48 (by decide)]
    rfl
  let d := 184 + savedOffset i + j
  have lo : 184 ≤ d := by dsimp [d]; omega
  have hi : d < 232 := by
    dsimp [d, savedOffset]
    have := i.isLt
    omega
  have pEq : savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j =
      (stackArea c.cpu).base + BitVec.ofNat 64 d := by
    rw [saved, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
  have gap (off n : Nat) (possible : off+n ≤ d) :
      n ≤ ((stackArea c.cpu).base + BitVec.ofNat 64 d - ((stackArea c.cpu).base + BitVec.ofNat 64 off)).toNat := by
    rw [bv_add_sub_add_left, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [pEq, localStack, BitVec.add_sub_cancel, BitVec.add_assoc, BitVec.add_assoc]
  refine ⟨gap 80 32 (by omega), gap 112 32 (by omega), gap 144 32 (by omega), ?_, c.stackByte d hi⟩
  have h := gap 0 80 (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

structure LoopOutcome {base : Val} (c : Call base) (front q : Cpu) : Prop where
  path : Path base c.auth front q
  live : q.ms = none
  pc : q.rip = base + 204#64
  stack : q.regs.get .rsp = localStack c.cpu
  output : q.regs.get .rbx = front.regs.get .rbx
  value : accumulator q = foldedRounds (original front) 255 (exponentValue c.cpu)
  kept : ∀ p, RoundPreserved front p → q.mem.read p = front.mem.read p

theorem complete_loop {base : Val} {c : Call base} {s : Cpu} (entry : EntryResult c s) :
    LoopOutcome c s (iterate base s 255) := by
  have body := iterate_exact entry.start entry.one 255 (by decide)
  have value := body.value
  rw [(short_prefixes (exponentValue c.cpu)).1] at value
  exact ⟨body.path, body.live, body.pc, body.stack, body.output, value, body.kept⟩

set_option maxHeartbeats 1500000 in
def exitEvents (s : Cpu) : List Event :=
  publicEvents powerOutputCode s ++ returnEvents (emitted s)

private theorem assemble {base : Val} (c : Call base) (front q : Cpu) (entry : EntryResult c front)
    (body : LoopOutcome c front q) :
    SerialResult c (returned (emitted q)) ∧
      LinkedReplay base c.auth q (exitEvents q) (returned (emitted q)) := by
  let s := emitted q
  let t := returned s
  have before := entry.path.trans body.path
  have qPC : q.rip = base + 204#64 := body.pc
  have qOutput : q.regs.get .rbx = (outputArea c.cpu).base := body.output.trans entry.output
  obtain ⟨store, stored⟩ := emit_observed c q body.live body.stack qOutput qPC (before.keepsCode c.wrapperCode c.wrapper)
  have middle := before.trans ⟨_, store⟩
  have sPC : s.rip = base + 239#64 := by
    change (emitted q).rip = _
    rw [stored.pc, qPC, BitVec.add_assoc]
    rfl
  have sStack : s.regs.get .rsp = localStack c.cpu :=
    (stored.registers .rsp (by decide)).trans body.stack
  have returnWord : s.mem.readSize .q (c.cpu.regs.get .rsp) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    obtain ⟨_, run⟩ := middle
    apply run.keeps_unwritable
    intro write
    have there := caller_region_contains_offset _ c.returnValid j fits
    rcases c.permissions.write _ write with scratch | output
    · exact c.stackReturn _ ⟨scratch, there⟩
    · exact c.outputReturn _ ⟨output, there⟩
  have saved (i : Fin 6) :
      s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = c.cpu.regs.get (savedReg i) := by
    refine (Mem.readN_congr _ _ _ 8 (fun j jfit => ?_)).trans (prologue_saves (prologue c) i)
    let p := savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j
    obtain ⟨snap, acc, sq, scratch, inside⟩ := save_distances c i j jfit
    have targetAway : ¬ (outputArea c.cpu).Contains p := fun h => c.stackOutput _ ⟨inside, h⟩
    have skip : s.mem.read p = q.mem.read p := by
      change (emitted q).mem.read p = _
      rw [stored.memory, qOutput]
      apply writes_outside
      exact caller_outside_delta _ c.outputValid _ targetAway
    have frame : RoundPreserved front p := by
      exact ⟨by rw [entry.start.stack]; exact scratch, by rw [entry.start.stack]; exact acc,
        by rw [entry.start.stack]; exact sq⟩
    exact skip.trans ((body.kept p frame).trans (entry.savedBytes p snap acc))
  have tail := run_return c s sPC stored.live (middle.keepsCode c.wrapperCode c.wrapper) sStack returnWord saved
  have full := middle.trans tail.path
  refine ⟨⟨full, tail.live, tail.pc, tail.sp, tail.status, tail.preserves, ?_, ?_⟩,
    store.append tail.observed⟩
  · have val := stored_value stored
    rw [qOutput] at val
    have out : fieldAt t (outputArea c.cpu).base = fieldAt s (outputArea c.cpu).base := by
      apply field_eq_of_bytes
      intro k
      change (returned s).mem.read _ = _
      rw [tail.memory]
    rw [out, val]
    have exact := body.value
    change accumulator q = _ at exact
    rw [exact, entry.input]
    rfl
  · intro p away
    obtain ⟨_, run⟩ := full
    exact run.keeps_unwritable p (fun write => away (c.permissions.write p write))

theorem run_serial {base : Val} (c : Call base) : SerialResult c (serial base c.cpu) := by
  have entry := run_entry c
  exact (assemble c (entered c.cpu) (loopDone base c.cpu) entry (complete_loop entry)).1

theorem exit_events_eq {base : Val} {c d : Call base} {s t x y : Cpu} (same : SameCallerPublic c d)
    (a : EntryResult c s) (b : EntryResult d t) (p : LoopOutcome c s x) (q : LoopOutcome d t y) :
    exitEvents x = exitEvents y := by
  have stack : localStack c.cpu = localStack d.cpu := by rw [localStack_sub, localStack_sub, same.stack]
  have xOut : x.regs.get .rbx = (outputArea c.cpu).base := p.output.trans a.output
  have yOut : y.regs.get .rbx = (outputArea d.cpu).base := q.output.trans b.output
  have sp := p.stack.trans (stack.trans q.stack.symm)
  have pc := p.pc.trans q.pc.symm
  have copy := output_events_eq ⟨p.live, q.live, pc, sp, xOut.trans (same.destination.trans yOut.symm)⟩
  have f := (emit_observed c x p.live p.stack xOut p.pc
    ((a.path.trans p.path).keepsCode c.wrapperCode c.wrapper)).2
  have g := (emit_observed d y q.live q.stack yOut q.pc
    ((b.path.trans q.path).keepsCode d.wrapperCode d.wrapper)).2
  have atPC : (emitted x).rip = (emitted y).rip := by rw [f.pc, g.pc, pc]
  have atSP := (f.registers .rsp (by decide)).trans (sp.trans (g.registers .rsp (by decide)).symm)
  rw [exitEvents, exitEvents, copy, return_events_eq f.live g.live atPC atSP]

def instructionBound : Nat := 255 * 400 + 39

set_option maxHeartbeats 2200000 in
private theorem stitch {base : Val} {c d : Call base} {s t x y : Cpu} (same : SameCallerPublic c d)
    (a : EntryResult c s) (b : EntryResult d t) (p : LoopOutcome c s x) (q : LoopOutcome d t y)
    {seen : List Event} (bound : seen.length ≤ 255 * 400)
    (left : LinkedReplay base c.auth s seen x) (right : LinkedReplay base d.auth t seen y) :
    ∃ events, events.length ≤ instructionBound ∧
      LinkedReplay base c.auth c.cpu events (returned (emitted x)) ∧
      LinkedReplay base d.auth d.cpu events (returned (emitted y)) := by
  have leftExit := (assemble c s x a p).2
  have rightExit := (assemble d t y b q).2
  have rightEntry := b.observed
  rw [← entry_events_eq same] at rightEntry
  rw [← exit_events_eq same a b p q] at rightExit
  refine ⟨_, ?_, (a.observed.append left).append leftExit, (rightEntry.append right).append rightExit⟩
  simp only [List.length_append, entry_events_length, exitEvents, return_events_length, publicEvents_length,
    instructionBound]
  have size : powerOutputCode.length = 8 := by decide +kernel
  omega

theorem serial_paired {base : Val} {c d : Call base} (same : SameCallerPublic c d) :
    ∃ events, events.length ≤ instructionBound ∧
      LinkedReplay base c.auth c.cpu events (serial base c.cpu) ∧
      LinkedReplay base d.auth d.cpu events (serial base d.cpu) := by
  have a := run_entry c
  have b := run_entry d
  have sp : localStack c.cpu = localStack d.cpu := by rw [localStack_sub, localStack_sub, same.stack]
  obtain ⟨seen, count, left, right⟩ := iterate_paired a.start b.start a.one b.one sp same.exponentAddress
    same.exponent 255 (by decide)
  exact stitch same a b (complete_loop a) (complete_loop b) (by omega) left right

end Crypto.Ed25519.FePow.X86_64
