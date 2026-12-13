import Proofs.KzgValidateG1.RISCVAccess

set_option maxRecDepth 22000
set_option maxHeartbeats 750000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.Baseline (CallAccess)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes read_region)
open Crypto.BlsG1Uncompress.ARM64 (readMemoryBytes tailValue)

def observedAt (base : Addr) (i n : Nat) (data : List Access := []) : Event :=
  .baseline (.fetch (base + BitVec.ofNat 64 i) n :: data)

def headTrace (base src : Addr) : List Event :=
  [observedAt base 32 4 [.read src .byte], observedAt base 36 4, observedAt base 40 4]

def tailTrace (base src : Addr) : List Event :=
  [observedAt base 44 4 [.read (src + 1#64) .byte], .halfword (base + 48#64) (src + 2#64),
    observedAt base 52 4, observedAt base 56 4 [.read (src + 4#64) .word],
    observedAt base 60 4] ++
    (List.range 5).flatMap (fun i => [observedAt base (64 + 8 * i) 4 [.read (src + BitVec.ofNat 64 (8 + 8 * i)) .double],
      observedAt base (68 + 8 * i) 4]) ++ [observedAt base 104 4]

def tailBlock : List Operation := tail ++ [tailBranch]

theorem head_checked : straightCheck 32 header = true := by decide +kernel
theorem tail_checked : straightCheck 44 tailBlock = true := by decide +kernel

local macro "reduce_rv" : tactic =>
  `(tactic| simp (config := {decide := true}) [
    scalar, orTail, tailBranch, Operation.observe, Operation.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Width.load, BitVec.add_assoc])

theorem head_straight (t : CPU) : follows header t := by
  simp only [header, follows]
  reduce_rv

theorem tail_straight (t : CPU) : follows tailBlock t := by
  simp only [tailBlock, tail, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, follows]
  reduce_rv

theorem head_observes {base : Addr} {t : CPU} (pc : t.pc = base + 32#64) :
    observations header t = headTrace base (t.reg 9#5) := by
  simp only [header, observations, headTrace, observedAt, pc]
  reduce_rv
  all_goals simp [pc, BitVec.add_assoc]

theorem tail_observes {base : Addr} {t : CPU} (pc : t.pc = base + 44#64) :
    observations tailBlock t = tailTrace base (t.reg 9#5) := by
  simp only [tailBlock, tail, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    observations, tailTrace, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
    List.cons_append, observedAt]
  reduce_rv
  all_goals simp [pc, orTail, BitVec.add_assoc, List.range]

theorem Ready.observed {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    {i n : Nat} {ds : List Access} (even : i % 2 = 0)
    (fits : i + n ≤ Crypto.Keccak256.byteLength Image.riscvInstructions + 2)
    (data : ∀ a ∈ ds, CallAccess (scopeAt base s) (memoryEvent a) ∧ a.permitted t.mem = true) :
    (observedAt base i n ds).owned (scopeAt base s) ∧ (observedAt base i n ds).allowed t.mem := by
  have fetch := owned_fetch (scope := scopeAt base s) r (fun _ h => .inl (.inl h)) fits
  have fetchGrant := can_fetch ready.code (by have := r.aligned; omega) even fits
  constructor
  · intro a member
    obtain ⟨raw, contained, rfl⟩ := List.mem_map.mp member
    rcases List.mem_cons.mp contained with rfl | hit
    · exact fetch
    · exact (data _ hit).1
  · apply List.all_eq_true.mpr
    intro a member
    rcases List.mem_cons.mp member with rfl | hit
    · exact fetchGrant
    · exact (data _ hit).2

theorem Ready.input_read {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    {off : Nat} {w : Crypto.RISCV64.Width} (fits : off + w.bytes ≤ 48) (aligned : off % w.bytes = 0) :
    CallAccess (scopeAt base s) (memoryEvent (.read (s.reg 10#5 + BitVec.ofNat 64 off) w)) ∧
      (Access.read (s.reg 10#5 + BitVec.ofNat 64 off) w).permitted t.mem = true := by
  have held p (h : (callerInput s).Contains p) : (scopeAt base s).protected p :=
    .inl (.inr (.inr (.inr (.inr h))))
  have start : (callerInput s).base.toNat % w.bytes = 0 := by
    have original := r.inputAlign
    change (s.reg 10#5).toNat % 8 = 0 at original
    change (s.reg 10#5).toNat % w.bytes = 0
    cases w
    · exact Nat.mod_one _
    · change (s.reg 10#5).toNat % 4 = 0
      omega
    · exact original
  change CallAccess (scopeAt base s) (memoryEvent (.read ((callerInput s).base + BitVec.ofNat 64 off) w)) ∧
    (Access.read ((callerInput s).base + BitVec.ofNat 64 off) w).permitted t.mem = true
  exact ⟨owned_read (region := callerInput s) r.inputValid held fits,
    read_region t.mem (callerInput s) r.inputValid ready.readInput w off fits start aligned⟩

private theorem head_legs {base : Addr} {s t : CPU} {r : Resources base s}
    (ready : Ready r t) {e : Event} (hit : e ∈ headTrace base (s.reg 10#5)) :
    e.owned (scopeAt base s) ∧ e.allowed t.mem := by
  simp only [headTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · apply ready.observed (by decide) (by decide +kernel)
    intro a member
    obtain rfl := List.mem_singleton.mp member
    have h := ready.input_read (off := 0) (w := .byte) (by decide) (by decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h
  · exact ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))
  · exact ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))

theorem header_plan {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (pc : t.pc = base + 32#64) (src : t.reg 9#5 = s.reg 10#5) :
    Plan base (scopeAt base s) t (headTrace base (s.reg 10#5)) (run header t) := by
  have trace := head_observes pc
  rw [src] at trace
  rw [← trace]
  refine block head_checked pc (by have := r.aligned; omega) (head_straight t) ?_ ?_
  · intro e mem
    exact (head_legs ready (trace ▸ mem)).1
  · intro e mem
    exact (head_legs ready (trace ▸ mem)).2

private theorem tail_legs {base : Addr} {s t : CPU} {r : Resources base s}
    (ready : Ready r t) {e : Event} (hit : e ∈ tailTrace base (s.reg 10#5)) :
    e.owned (scopeAt base s) ∧ e.allowed t.mem := by
  unfold tailTrace at hit
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (((rfl | rfl | rfl | rfl | rfl) | middle) | rfl)
  · apply ready.observed (by decide) (by decide +kernel)
    intro a member
    obtain rfl := List.mem_singleton.mp member
    exact ready.input_read (off := 1) (w := .byte) (by decide) (by decide)
  · have fetch := owned_fetch (scope := scopeAt base s) r (fun _ h => .inl (.inl h))
      (i := 48) (n := 4) (by decide +kernel)
    have held p (h : (callerInput s).Contains p) : (scopeAt base s).protected p :=
      .inl (.inr (.inr (.inr (.inr h))))
    have data := owned_half (i := 2) r.inputValid held (by change 2 + 2 ≤ 48; decide)
    have aligned : (callerInput s).base.toNat % 2 = 0 := by have := r.inputAlign; omega
    have allows := can_half (i := 2) r.inputValid ready.readInput (by change 2 + 2 ≤ 48; decide) aligned (by decide)
    refine ⟨?_, allows⟩
    intro a has
    simp only [Event.accesses, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl
    · exact fetch
    · exact data
  · exact ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))
  · apply ready.observed (by decide) (by decide +kernel)
    intro a member
    obtain rfl := List.mem_singleton.mp member
    exact ready.input_read (off := 4) (w := .word) (by decide) (by decide)
  · exact ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))
  · obtain ⟨i, contained, member⟩ := List.mem_flatMap.mp middle
    have small := List.mem_range.mp contained
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · apply ready.observed (by omega) (by change 64 + 8 * i + 4 ≤ 268; omega)
      intro a uses
      obtain rfl := List.mem_singleton.mp uses
      exact ready.input_read (off := 8 + 8 * i) (w := .double)
        (by change 8 + 8 * i + 8 ≤ 48; omega) (by change (8 + 8 * i) % 8 = 0; omega)
    · exact ready.observed (by omega) (by change 68 + 8 * i + 4 ≤ 268; omega)
        (fun _ h => False.elim (List.not_mem_nil h))
  · exact ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))

theorem tail_plan {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (pc : t.pc = base + 44#64) (src : t.reg 9#5 = s.reg 10#5) :
    Plan base (scopeAt base s) t (tailTrace base (s.reg 10#5)) (run tailBlock t) := by
  have trace := tail_observes pc
  rw [src] at trace
  rw [← trace]
  refine block tail_checked pc (by have := r.aligned; omega) (tail_straight t) ?_ ?_
  · intro e mem
    exact (tail_legs ready (trace ▸ mem)).1
  · intro e mem
    exact (tail_legs ready (trace ▸ mem)).2

theorem tail_block_effect {t : CPU} :
    ScanFrame t (run tailBlock t) ∧
      (run tailBlock t).pc = t.pc + (if tailValue t.mem (t.reg 9#5) = 0 then 64#64 else 184#64) := by
  simp only [tailBlock, run_append, run_cons, run_nil]
  generalize hscan : run tail t = scanned
  have scan := tailEffect t
  rw [hscan] at scan
  have branched := tailBranchEffect scanned
  rw [scan.2.1, scan.2.2] at branched
  refine ⟨⟨branched.1.input.trans scan.1.input, branched.1.output.trans scan.1.output,
    branched.1.stack.trans scan.1.stack, branched.1.globalPointer.trans scan.1.globalPointer,
    branched.1.threadPointer.trans scan.1.threadPointer, branched.1.memory.trans scan.1.memory⟩, ?_⟩
  rw [branched.2]
  split <;> simp_all [BitVec.add_assoc]

#print axioms header_plan
#print axioms tail_plan

end Crypto.KzgValidateG1.RISCV64
