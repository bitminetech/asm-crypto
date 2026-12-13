import Proofs.KzgValidateG1.RISCVDispatch
import Proofs.KzgValidateG1.RISCVInfinityEffects

set_option maxRecDepth 22000
set_option maxHeartbeats 650000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.Baseline (CallAccess)
open Crypto.BlsG1Uncompress.RISCV64 (read_region write_region callerOutput)

def copyInitOffset (y : Bool) : Nat := if y then 142 else 108

def copyLoopOffset (y : Bool) : Nat := if y then 160 else 124

def copySetupTrace (base : Addr) (y : Bool) : List Event :=
  let o := copyInitOffset y
  [observedAt base o 4, observedAt base (o + 4) 4, observedAt base (o + 8) 4,
    observedAt base (o + 12) (if y then 4 else 2), observedAt base (o + (if y then 16 else 14)) 2]

def copyLoopTrace (base : Addr) (y : Bool) (src dst : Addr) : List Event :=
  let o := copyLoopOffset y
  [observedAt base o 4 [.read src .double], observedAt base (o + 4) 4 [.write dst .double],
    observedAt base (o + 8) 2, observedAt base (o + 10) 2, observedAt base (o + 12) 2,
    observedAt base (o + 14) 4]

def zeroSetupTrace (base : Addr) : List Event := [observedAt base 178 4, observedAt base 182 2]

def zeroLoopTrace (base dst : Addr) : List Event :=
  [observedAt base 184 4 [.write dst .double], observedAt base 188 2,
    observedAt base 190 2, observedAt base 192 4]

theorem infinity_layout :
    (∀ y, straightCheck (copyInitOffset y) (copySetup y) = true ∧
      straightCheck (copyLoopOffset y) copyIteration = true) ∧
    straightCheck 178 zeroSetup = true ∧ straightCheck 184 zeroIteration = true ∧
    straightCheck 196 [success] = true := by decide +kernel

local macro "reduce_stores" : tactic =>
  `(tactic| simp (config := {decide := true}) [
    copyInitOffset, copyLoopOffset, copySetup, copyIteration, zeroSetup, zeroIteration, success,
    scalar, Crypto.BlsFp6Mul.RISCV64.move, Crypto.Poly1305.RISCV64.scalar, follows,
    Operation.width, Operation.observe, Operation.step, observations, observedAt,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.width, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.width, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, BitVec.add_assoc])

theorem copy_setup_trace {base : Addr} (y : Bool) (t : CPU)
    (pc : t.pc = base + BitVec.ofNat 64 (copyInitOffset y)) :
    follows (copySetup y) t ∧ observations (copySetup y) t = copySetupTrace base y := by
  unfold copySetupTrace
  cases y <;> reduce_stores <;> simp [copyInitOffset, pc, BitVec.add_assoc]

theorem copy_loop_trace {base : Addr} (y : Bool) (t : CPU)
    (pc : t.pc = base + BitVec.ofNat 64 (copyLoopOffset y)) :
    follows copyIteration t ∧ observations copyIteration t =
      copyLoopTrace base y (t.reg 29#5) (t.reg 30#5) := by
  unfold copyLoopTrace
  cases y <;> reduce_stores <;> simp [copyLoopOffset, pc, BitVec.add_assoc]

theorem zero_setup_trace {base : Addr} (t : CPU) (pc : t.pc = base + 178#64) :
    follows zeroSetup t ∧ observations zeroSetup t = zeroSetupTrace base := by
  unfold zeroSetupTrace
  reduce_stores
  all_goals simp [pc, BitVec.add_assoc]

theorem zero_loop_trace {base : Addr} (t : CPU) (pc : t.pc = base + 184#64) :
    follows zeroIteration t ∧ observations zeroIteration t = zeroLoopTrace base (t.reg 30#5) := by
  unfold zeroLoopTrace
  reduce_stores
  all_goals simp [pc, BitVec.add_assoc]

theorem Ready.literal_read {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    {off : Nat} (fits : off + 8 ≤ 48) (aligned : off % 8 = 0) :
    CallAccess (scopeAt base s) (memoryEvent (.read (oneBase base + BitVec.ofNat 64 off) .double)) ∧
      (Access.read (oneBase base + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  have held p (h : (literalArea base).Contains p) : (scopeAt base s).protected p := .inl (.inl (.inr h))
  have start : (literalArea base).base.toNat % 8 = 0 := by
    change (base + 10464#64).toNat % 8 = 0
    have original := r.aligned
    rw [BitVec.toNat_add]
    change (base.toNat + 10464) % 2^64 % 8 = 0
    omega
  change CallAccess (scopeAt base s) (memoryEvent (.read ((literalArea base).base + BitVec.ofNat 64 off) .double)) ∧
    (Access.read ((literalArea base).base + BitVec.ofNat 64 off) .double).permitted t.mem = true
  exact ⟨owned_read (region := literalArea base) r.literalValid held fits,
    read_region t.mem (literalArea base) r.literalValid ready.readLiteral .double off fits start aligned⟩

theorem Ready.output_write {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    {off : Nat} (fits : off + 8 ≤ 144) (aligned : off % 8 = 0) :
    CallAccess (scopeAt base s) (memoryEvent (.write (s.reg 11#5 + BitVec.ofNat 64 off) .double)) ∧
      (Access.write (s.reg 11#5 + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  have held p (h : (output s).Contains p) : (scopeAt base s).exclusive p := .inr h
  change CallAccess (scopeAt base s) (memoryEvent (.write ((output s).base + BitVec.ofNat 64 off) .double)) ∧
    (Access.write ((output s).base + BitVec.ofNat 64 off) .double).permitted t.mem = true
  exact ⟨owned_write (region := output s) r.outputValid held fits,
    write_region t.mem (output s) r.outputValid ready.writeOutput .double off fits r.outputAlign aligned⟩

theorem init_copy_plan {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (y : Bool) (pc : t.pc = base + BitVec.ofNat 64 (copyInitOffset y)) :
    Plan base (scopeAt base s) t (copySetupTrace base y) (run (copySetup y) t) := by
  obtain ⟨straight, trace⟩ := copy_setup_trace y t pc
  have right {e : Event} (h : e ∈ copySetupTrace base y) : e.owned (scopeAt base s) ∧ e.allowed t.mem := by
    cases y <;>
      simp only [copySetupTrace, copyInitOffset, List.mem_cons, List.not_mem_nil, or_false,
        Bool.false_eq_true, ↓reduceIte, ite_true] at h <;>
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
      exact ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))
  rw [← trace]
  exact block (infinity_layout.1 y).1 pc (by have := r.aligned; omega) straight
    (fun e h => (right (trace ▸ h)).1) (fun e h => (right (trace ▸ h)).2)

theorem copy_step_plan {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (y : Bool) (pc : t.pc = base + BitVec.ofNat 64 (copyLoopOffset y)) {src dst : Nat}
    (points : t.reg 29#5 = oneBase base + BitVec.ofNat 64 src ∧
      t.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 dst)
    (fits : src + 8 ≤ 48 ∧ dst + 8 ≤ 144) (align : src % 8 = 0 ∧ dst % 8 = 0) :
    Plan base (scopeAt base s) t (copyLoopTrace base y (t.reg 29#5) (t.reg 30#5)) (run copyIteration t) := by
  obtain ⟨straight, trace⟩ := copy_loop_trace y t pc
  have right {e : Event} (h : e ∈ copyLoopTrace base y (t.reg 29#5) (t.reg 30#5)) :
      e.owned (scopeAt base s) ∧ e.allowed t.mem := by
    cases y <;>
      simp only [copyLoopTrace, copyLoopOffset, List.mem_cons, List.not_mem_nil, or_false,
        Bool.false_eq_true, ↓reduceIte, ite_true] at h <;>
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply ready.observed (by decide) (by decide +kernel)
    all_goals intro a has
    all_goals first | exact False.elim (List.not_mem_nil has) |
      (obtain rfl := List.mem_singleton.mp has
       first | (rw [points.1]; exact ready.literal_read fits.1 align.1) |
               (rw [points.2]; exact ready.output_write fits.2 align.2))
  rw [← trace]
  exact block (infinity_layout.1 y).2 pc (by have := r.aligned; omega) straight
    (fun e h => (right (trace ▸ h)).1) (fun e h => (right (trace ▸ h)).2)

theorem init_zero_plan {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (pc : t.pc = base + 178#64) :
    Plan base (scopeAt base s) t (zeroSetupTrace base) (run zeroSetup t) := by
  obtain ⟨straight, trace⟩ := zero_setup_trace t pc
  have right {e : Event} (h : e ∈ zeroSetupTrace base) : e.owned (scopeAt base s) ∧ e.allowed t.mem := by
    simp only [zeroSetupTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      exact ready.observed (by decide) (by decide +kernel) (fun _ h => False.elim (List.not_mem_nil h))
  rw [← trace]
  exact block infinity_layout.2.1 pc (by have := r.aligned; omega) straight
    (fun e h => (right (trace ▸ h)).1) (fun e h => (right (trace ▸ h)).2)

theorem zero_step_plan {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (pc : t.pc = base + 184#64) {dst : Nat}
    (point : t.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 dst)
    (fits : dst + 8 ≤ 144) (align : dst % 8 = 0) :
    Plan base (scopeAt base s) t (zeroLoopTrace base (t.reg 30#5)) (run zeroIteration t) := by
  obtain ⟨straight, trace⟩ := zero_loop_trace t pc
  have right {e : Event} (h : e ∈ zeroLoopTrace base (t.reg 30#5)) :
      e.owned (scopeAt base s) ∧ e.allowed t.mem := by
    simp only [zeroLoopTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      apply ready.observed (by decide) (by decide +kernel)
    all_goals intro a has
    all_goals first | exact False.elim (List.not_mem_nil has) |
      (obtain rfl := List.mem_singleton.mp has; rw [point]; exact ready.output_write fits align)
  rw [← trace]
  exact block infinity_layout.2.2.1 pc (by have := r.aligned; omega) straight
    (fun e h => (right (trace ▸ h)).1) (fun e h => (right (trace ▸ h)).2)

theorem success_plan {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (pc : t.pc = base + 196#64) :
    Plan base (scopeAt base s) t [observedAt base 196 2] (success.step t) := by
  have trace : observations [success] t = [observedAt base 196 2] := by
    reduce_stores
    all_goals rw [pc]
  have leg := ready.observed (i := 196) (n := 2) (ds := []) (by decide) (by decide +kernel)
    (fun _ h => False.elim (List.not_mem_nil h))
  rw [← trace]
  exact block infinity_layout.2.2.2 pc (by have := r.aligned; omega) trivial
    (fun e h => List.mem_singleton.mp (trace ▸ h) ▸ leg.1)
    (fun e h => List.mem_singleton.mp (trace ▸ h) ▸ leg.2)

end Crypto.KzgValidateG1.RISCV64
