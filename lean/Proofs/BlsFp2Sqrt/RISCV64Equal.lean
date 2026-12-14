import Proofs.BlsFp2Sqrt.ExclusiveCell
import Proofs.BlsFp2Sqrt.RISCVClipped
import Proofs.BlsFp2Inverse.RISCVFullInverse
import Proofs.BlsFp2Sqrt.RISCVFinish
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)

open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_regs view_pc restrictMem restricted_read8 restore_replay)
open Crypto.BlsFpInverse.RISCV64.Standard (EnclosingFull EnclosingSail restore_enclosing widen_placement)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay CheckedSailImage)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_power)

structure Result {base : Addr} (c : Resources base) (out : CPU) : Prop where
  status : out.reg 10#5 = if accepted c.cpu then 0#64 else 10#64
  value : ∀ result, reference (inputValue c.cpu) = some result → resultValues out.mem (outputArea c.cpu).base = result
  failure : accepted c.cpu = false → ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r

structure Shared {base : Addr} (left right : Resources base) : Prop where
  input : (inputArea left.cpu).base = (inputArea right.cpu).base
  output : (outputArea left.cpu).base = (outputArea right.cpu).base
  stack : left.cpu.reg 2 = right.cpu.reg 2
  link : left.cpu.reg 1 = right.cpu.reg 1
  status : accepted left.cpu = accepted right.cpu

structure Resources.Environment {base : Addr} (c : Resources base) where
  memory : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  state : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} {c : Resources base} (env : c.Environment) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.memory base 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

private theorem output_agreement {base : Addr} (c : Resources base) {s t : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s t) :
    resultValues s.mem (outputArea c.cpu).base = resultValues t.mem (outputArea c.cpu).base := by
  have chunk (i : Fin 2) :
      readWords s.mem ((outputArea c.cpu).base + BitVec.ofNat 64 (48 * Fin.val i)) =
      readWords t.mem ((outputArea c.cpu).base + BitVec.ofNat 64 (48 * Fin.val i)) := by
    have range : 48 * Fin.val i + 48 ≤ 96 := by have := i.isLt; omega
    apply read_field_agree _ (regionSlice_valid _ (48 * Fin.val i) 48 c.output.extent range)
    exact fun p hit => same.memory p (.inr (.inr (regionSlice_inside _ (48 * Fin.val i) 48 c.output.extent range p hit)))
  have lo := chunk 0
  simp only [show BitVec.ofNat 64 (48 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] at lo
  have hi : readWords s.mem ((outputArea c.cpu).base+48#64) = readWords t.mem ((outputArea c.cpu).base+48#64) := chunk 1
  unfold resultValues readFp2
  rw [lo, hi]

inductive FullPath (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | empty (s : CPU) : FullPath base s [] s
  | segment {i : Image} {s t : CPU} {trace : List (List Access)}
      (path : Replay (codeBytes i) (codeBase base i) s trace t) : FullPath base s trace t
  | power {s t : CPU} {trace : List (List Access)}
      (path : BlsFpPow.RISCV64.Standard.Native (powerAt base) s trace t) : FullPath base s trace t
  | inverse {s t : CPU} {trace : List (List Access)}
      (path : EnclosingFull (base := inverseAt base) s trace t) : FullPath base s trace t
  | append {s m t : CPU} {a b : List (List Access)} (first : FullPath base s a m)
      (last : FullPath base m b t) : FullPath base s (a ++ b) t

private theorem realize_segment_full {base : Addr} {c : Resources base} {i : Image}
    {s t full current : CPU} {events : List (List Access)}
    (path : Replay (codeBytes i) (codeBase base i) s events t)
    (certified : CheckedSailImage (codeBytes i)) (mapping : Mapped base s) (permission : UnderScope (clipped c) s)
    (small : s = view (scope base c.cpu) full)
    (env : c.Environment) (tick : Nat)
    (agree : BorrowAgreement (scope base c.cpu).protected full current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ raw final out, Replay (codeBytes i) (codeBase base i) full events raw ∧ t = view (scope base c.cpu) raw ∧
      (∀ p, ¬(scope base c.cpu).exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailPath env.memory base tick machine current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected raw out := by
  have rights := path.borrowed_accesses permission
  obtain ⟨raw, replay, seen, frame⟩ := restore_replay path full small
  have held := resources_code_held c i
  obtain ⟨out, scheduled, result⟩ := replay.scheduled env.memory tick agree
    (fun e he a ha => within_scope (rights e he a ha)) (fun j h => held j (by omega))
  have placed : ChunkCodePlacement (codeBytes i) (codeBase base i) full.mem := by
    apply widen_placement (sc := scope base c.cpu)
    refine ⟨(c.placed i).window, ?_, certified.packed⟩
    change (view (scope base c.cpu) full).mem.canExec (codeBase base i) _ = true
    rw [← small]
    exact mapping.executable i
  have scheduleCode : ScheduledCode env.memory (codeBytes i) (codeBase base i) current := by
    refine ⟨?_, ⟨placed.window, ?_, placed.packed⟩, fun off fits => held off (by omega), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      have code := mapping.encoded i j fits
      change UInt8.ofBitVec (s.mem.read8 (codeBase base i + BitVec.ofNat 64 j)) = _ at code
      rw [small, view_mem, restricted_read8] at code
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans code
    · have same (j : Nat) (fits : j < byteLength (codeBytes i) + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans placed.executable
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength (codeBytes i) + 2) :=
        env.memory.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨final, sail, related, stable⟩ := scheduled.to_sail certified scheduleCode env.ram rights board state
  exact ⟨raw, final, out, replay, seen, frame, .segment sail, related, stable, result⟩

private theorem scheduled_full {base : Addr} {c : Resources base} {s t : CPU} {trace : List (List Access)}
    (path : Native (clipped c) s trace t) (env : c.Environment)
    (tick : Nat) {machine : Machine} {full current : CPU}
    (small : s = view (scope base c.cpu) full) (board : ScalarBoard machine) (state : StateAgrees machine current)
    (agree : BorrowAgreement (scope base c.cpu).protected full current) :
    ∃ raw final out, FullPath base full trace raw ∧ t = view (scope base c.cpu) raw ∧
      (∀ p, ¬(scope base c.cpu).exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailPath env.memory base tick machine current trace final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected raw out := by
  induction path generalizing tick machine full current with
  | empty =>
    exact ⟨full, machine, current, .empty _, small, fun _ _ => rfl,
      .empty _ _ _, state, fun _ _ => rfl, agree⟩
  | segment mapping permission verified run =>
    obtain ⟨raw, final, out, replay, seen, frame, path, state, stable, related⟩ :=
      realize_segment_full run verified mapping permission small env tick agree board state
    exact ⟨raw, final, out, .segment replay, seen, frame, path, state, stable, related⟩
  | power permission run =>
    obtain ⟨raw, replay, seen, frame⟩ := restore_power run full small
    have rights := run.borrowed permission
    have held : BlsFpPow.RISCV64.Standard.CodeHeld (powerAt base) (scope base c.cpu).protected :=
      ⟨resources_code_held c .power, fun i fits => by
        rw [power_product] at *
        exact resources_code_held c .multiply i fits⟩
    obtain ⟨out, scheduled, borrowed⟩ := replay.schedule env.memory held rights tick current agree
    obtain ⟨final, positive, related, stable⟩ := scheduled.to_sail ⟨held, env.ram⟩ rights board state
    exact ⟨raw, final, out, .power replay, seen, frame, .power positive, related, stable, borrowed⟩
  | inverse child permission included run =>
    obtain ⟨raw, final, out, replay, seen, frame, path, state, stable, related⟩ :=
      restore_enclosing included permission run small tick agree env.ram board state
    exact ⟨raw, final, out, .inverse replay, seen, frame, .inverse path, state, stable, related⟩
  | @append s middle out head tail _ _ ihFirst ihLast =>
    obtain ⟨mid, mMid, running, firstFull, seen, firstFrame, first, midState, midStable, midRelated⟩ :=
      ihFirst tick small board state agree
    obtain ⟨raw, mFinal, final, lastFull, lastSeen, lastFrame, last, lastState, lastStable, lastRelated⟩ :=
      ihLast (tick + head.length) seen (board.of_system midStable) midState midRelated
    exact ⟨raw, mFinal, final, .append firstFull lastFull, lastSeen,
      fun p h => (lastFrame p h).trans (firstFrame p h), .append first last,
      lastState, midStable.trans lastStable, lastRelated⟩

def Executed {base : Addr} (c : Resources base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution env events out ∧
    ∃ serial, FullPath base c.cpu events serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

theorem realize {base : Addr} (c : Resources base) (env : c.Environment) {serial : CPU} {events : List (List Access)}
    (path : Native (clipped c) (clipped c).cpu events serial) (facts : CallResult (clipped c) serial) :
    ∃ actual, Executed c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  obtain ⟨raw, final, actual, whole, seen, unchanged, scheduled, state, system, agreed⟩ :=
    scheduled_full path env 0 rfl env.board env.state (BorrowAgreement.refl _ _)
  have same (r : Reg) : actual.reg r = serial.reg r := by rw [seen]; simp only [CPU.reg, agreed.registers, view_regs]
  have output := output_agreement c agreed
  have start : (clipped c).cpu = view (scope base c.cpu) c.cpu := rfl
  have input : inputValue (clipped c).cpu = inputValue c.cpu := view_input _ _
  have ok : accepted (clipped c).cpu = accepted c.cpu := by rw [accepted, accepted, input]
  refine ⟨actual, ⟨⟨final, scheduled, state, system⟩, raw, whole, unchanged⟩,
    ⟨(same _).trans (by rw [facts.status, ok]), ?_, ?_, ?_, ?_, (same _).trans facts.stack,
      fun i => (same _).trans (facts.saved i), fun r h => (same r).trans (facts.platform r h)⟩, ?_⟩
  · intro value answer
    have val := facts.value value (by rw [input]; exact answer)
    rw [← output]
    rw [seen] at val
    change resultValues (view (scope base c.cpu) raw).mem (outputArea c.cpu).base = _ at val
    simpa only [resultValues, readFp2, readWords, view_mem, restricted_read64] using val
  · intro fail p held
    have unchangedOut := facts.failure (ok.trans fail) p held
    have hit : (scope base c.cpu).exclusive p := .inr held
    rw [seen, start, view_mem, view_mem, exclusive_cell hit, exclusive_cell hit] at unchangedOut
    exact (agreed.memory p (.inr hit)).symm.trans unchangedOut
  · intro p held stack out
    exact (agreed.memory p held).symm.trans (unchanged p (fun hit => hit.elim stack out))
  · have pc := facts.pc
    rw [seen, view_pc] at pc
    exact agreed.pc.symm.trans pc
  · intro e present a accessed
    obtain ⟨original, included, rfl⟩ := List.mem_map.mp accessed
    exact path.borrowed e present original included

private theorem clipped_public {base : Addr} {c d : Resources base}
    (pub : Shared c d) : SamePublic (clipped c) (clipped d) := by
  refine ⟨pub.input, pub.output, pub.stack, pub.link, ?_⟩
  change accepted (view (scope base c.cpu) c.cpu) = accepted (view (scope base d.cpu) d.cpu)
  simpa only [accepted, view_input] using pub.status

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun c env events out => Executed c env events out
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic := Shared

namespace bls_fp2_sqrt

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_,_,trace,limit,path,_,facts,_⟩ := whole_pair (SamePublic.refl (clipped c))
    obtain ⟨out,scheduled,value,permitted⟩ := realize c env path facts
    exact ⟨out,trace,scheduled,limit,value,permitted⟩
  · intro base c d envC envD shared _
    obtain ⟨_,_,trace,_,pathC,pathD,factsC,factsD⟩ := whole_pair (clipped_public shared)
    obtain ⟨outC,runC,_,_⟩ := realize c envC pathC factsC
    obtain ⟨outD,runD,_,_⟩ := realize d envD pathD factsD
    exact ⟨outC,outD,trace,trace.length,⟨runC,rfl⟩,⟨runD,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp2_sqrt
end Crypto.BlsFp2Sqrt.RISCV64
