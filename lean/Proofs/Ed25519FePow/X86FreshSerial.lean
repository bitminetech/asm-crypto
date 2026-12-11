import Proofs.Ed25519FePow.X86FreshReturn

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset bv_add_sub_add_left caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.X86_64 (savedReg)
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
private theorem assemble {base : Val} (c : Call base) (front q : Cpu) (entry : EntryResult c front)
    (body : LoopOutcome c front q) : SerialResult c (returned (emitted q)) := by
  let s := emitted q
  let t := returned s
  have before := entry.path.trans body.path
  have qPC : q.rip = base + 204#64 := body.pc
  have qOutput : q.regs.get .rbx = (outputArea c.cpu).base := body.output.trans entry.output
  obtain ⟨store, stored⟩ := emit c q body.live body.stack qOutput qPC (before.keepsCode c.wrapperCode c.wrapper)
  have middle := before.trans store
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
  refine ⟨full, tail.live, tail.pc, tail.sp, tail.status, tail.preserves, ?_, ?_⟩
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
  exact assemble c (entered c.cpu) (loopDone base c.cpu) entry (complete_loop entry)

end Crypto.Ed25519.FePow.X86_64
