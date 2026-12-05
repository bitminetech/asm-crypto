import Proofs.BlsFp12CyclotomicPow.RISCVPositiveSeed
import Proofs.BlsFp12CyclotomicPow.RISCVZeroSeed
import Proofs.BlsFp12CyclotomicPow.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width reg_put reg_advance)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked publicPath)
open Crypto.AES128CTR.RISCV64 (linear_run_pc)

theorem core_observations (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map .core) s = Crypto.AES128CTR.RISCV64.observations (shape ops) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    exact congrArg (op.accesses s :: ·) (ih (op.step s))

theorem core_execute (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    execute (ops.map .core) s = Crypto.AES128CTR.RISCV64.runDecoded (shape ops) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (op.step s)

theorem capture_public {s t : CPU} (same : SamePublic s t) :
    observations capture s = observations capture t := by
  have allocation := sized_phase_public frame_checks.2.2.2.2.2.1 (by decide +kernel) same.pc (by intro r member; change r ∈ ([] : List Crypto.RISCV64.Reg) at member; cases member)
  have left := allocate_effect s
  have right := allocate_effect t
  have afterPC : (execute (allocate.map .core) s).pc = (execute (allocate.map .core) t).pc := by rw [left.1, right.1, same.pc]
  have afterSP : (execute (allocate.map .core) s).reg 2#5 = (execute (allocate.map .core) t).reg 2#5 := by
    rw [left.2.1, right.2.1, savedArea_base, savedArea_base, same.stack]
  have frame := sized_phase_public frame_checks.2.2.2.2.2.2.1 (by decide +kernel) afterPC
    (by
      intro r member
      change r ∈ [2#5] at member
      have eq : r = 2#5 := by simpa using member
      exact eq.symm ▸ afterSP)
  have addr (q : CPU) : (execute saveFrame q).reg 12#5 = q.reg 12#5 := by
    unfold CPU.reg
    rw [(save_effect q).1]
    simp (config := {decide := true}) [CPU.put]
  have args {u v : CPU} (pc : u.pc = v.pc) (read : u.reg 12#5 = v.reg 12#5) :
      observations captureArgs u = observations captureArgs v := by
    have form (q : CPU) : observations captureArgs q =
        [[Access.fetch q.pc 2], [Access.fetch (q.pc + 2#64) 2],
          [Access.fetch (q.pc + 2#64 + 2#64) 4, Access.read (q.reg 12#5 + 0#64) .double]] := by
      simp (config := {decide := true}) [captureArgs, observations, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
        Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
        Crypto.RISCV64.Op.accesses, Instruction.step, reg_put, reg_advance, CPU.advance, CPU.reg, CPU.put, BitVec.add_assoc]
    rw [form u, form v, pc, read]
  have tail := args (u := execute saveFrame s) (v := execute saveFrame t)
    (by rw [(save_effect s).2.1, (save_effect t).2.1, same.pc])
    ((addr s).trans (same.exponentPtr.trans (addr t).symm))
  simp only [capture, observations_append, save_partition, core_observations]
  exact congrArg₂ List.append
    (congrArg₂ List.append allocation frame)
    tail

theorem return_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations restoreFrame s = observations restoreFrame t := by
  have restore := sized_phase_public frame_checks.2.2.2.2.2.2.2.1 (by decide +kernel) pc
    (by
      intro r member
      change r ∈ [2#5] at member
      have eq : r = 2#5 := by simpa using member
      exact eq.symm ▸ sp)
  have endPC : (execute (release.map .core) s).pc = (execute (release.map .core) t).pc := by
    rw [core_execute, core_execute, linear_run_pc (shape release) s (by decide +kernel),
      linear_run_pc (shape release) t (by decide +kernel), pc]
  have returned := sized_phase_public frame_checks.2.2.2.2.2.2.2.2 (by decide +kernel) endPC (by intro r member; change r ∈ ([] : List Crypto.RISCV64.Reg) at member; cases member)
  rw [show restoreFrame = release.map .core ++ finish.map .core from rfl]
  simp only [observations_append, core_observations]
  exact congrArg₂ List.append restore returned

private theorem copy_observations {s t : CPU} (pc : s.pc = t.pc)
    (src : s.reg 29#5 = t.reg 29#5) (dst : s.reg 30#5 = t.reg 30#5) :
    observations copyCycle s = observations copyCycle t := by
  have form (q : CPU) : observations copyCycle q =
      [[Access.fetch q.pc 4, Access.read (q.reg 29#5 + 0#64) .double],
       [Access.fetch (q.pc + 4#64) 4, Access.write (q.reg 30#5 + 0#64) .double],
       [Access.fetch (q.pc + 4#64 + 4#64) 2],
       [Access.fetch (q.pc + 4#64 + 4#64 + 2#64) 2],
       [Access.fetch (q.pc + 4#64 + 4#64 + 2#64 + 2#64) 2],
       [Access.fetch (q.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64) 4]] := by
    simp (config := {decide := true}) [copyCycle, observations, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar, Op.accesses,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Instruction.step, reg_put, reg_advance,
        CPU.advance, CPU.reg, CPU.put, BitVec.add_assoc]
  rw [form s, form t, pc, src, dst]

private theorem zero_observations {s t : CPU} (pc : s.pc = t.pc) (dst : s.reg 30#5 = t.reg 30#5) :
    observations zeroCycle s = observations zeroCycle t := by
  have form (q : CPU) : observations zeroCycle q =
      [[Access.fetch q.pc 4, Access.write (q.reg 30#5 + 0#64) .double],
       [Access.fetch (q.pc + 4#64) 2], [Access.fetch (q.pc + 4#64 + 2#64) 2],
       [Access.fetch (q.pc + 4#64 + 2#64 + 2#64) 4]] := by rfl
  rw [form s, form t, pc, dst]

theorem copy_public (n : Nat) {s t : CPU} (pc : s.pc = t.pc)
    (src : s.reg 29#5 = t.reg 29#5) (dst : s.reg 30#5 = t.reg 30#5) (cnt : s.reg 7#5 = t.reg 7#5) :
    loopObservations copyCycle n s = loopObservations copyCycle n t ∧
    (loop copyCycle n s).pc = (loop copyCycle n t).pc ∧
    (loop copyCycle n s).reg 29#5 = (loop copyCycle n t).reg 29#5 ∧
    (loop copyCycle n s).reg 30#5 = (loop copyCycle n t).reg 30#5 ∧
    (loop copyCycle n s).reg 7#5 = (loop copyCycle n t).reg 7#5 := by
  induction n with
  | zero => exact ⟨rfl, pc, src, dst, cnt⟩
  | succ n ih =>
    let a := loop copyCycle n s
    let b := loop copyCycle n t
    have au := copy_cycle a
    have bu := copy_cycle b
    refine ⟨congrArg₂ List.append ih.1 (copy_observations ih.2.1 ih.2.2.1 ih.2.2.2.1), ?_, ?_, ?_, ?_⟩
    · exact au.2.2.2.2.trans (by rw [show a.reg 7 = b.reg 7 from ih.2.2.2.2, show a.pc = b.pc from ih.2.1, ← bu.2.2.2.2]; rfl)
    · exact au.2.1.trans ((congrArg (· + 8#64) ih.2.2.1).trans bu.2.1.symm)
    · exact au.2.2.1.trans ((congrArg (· + 8#64) ih.2.2.2.1).trans bu.2.2.1.symm)
    · exact au.2.2.2.1.trans ((congrArg (· - 1#64) ih.2.2.2.2).trans bu.2.2.2.1.symm)

theorem zeros_public (n : Nat) {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 30#5 = t.reg 30#5) (cnt : s.reg 7#5 = t.reg 7#5) :
    loopObservations zeroCycle n s = loopObservations zeroCycle n t ∧
    (loop zeroCycle n s).pc = (loop zeroCycle n t).pc ∧
    (loop zeroCycle n s).reg 30#5 = (loop zeroCycle n t).reg 30#5 ∧
    (loop zeroCycle n s).reg 7#5 = (loop zeroCycle n t).reg 7#5 := by
  induction n with
  | zero => exact ⟨rfl, pc, dst, cnt⟩
  | succ n ih =>
    let a := loop zeroCycle n s
    let b := loop zeroCycle n t
    have au := zero_cycle a
    have bu := zero_cycle b
    refine ⟨congrArg₂ List.append ih.1 (zero_observations ih.2.1 ih.2.2.1), ?_, ?_, ?_⟩
    · exact au.2.2.2.trans (by rw [show a.reg 7 = b.reg 7 from ih.2.2.2, show a.pc = b.pc from ih.2.1, ← bu.2.2.2]; rfl)
    · exact au.2.1.trans ((congrArg (· + 8#64) ih.2.2.1).trans bu.2.1.symm)
    · exact au.2.2.1.trans ((congrArg (· - 1#64) ih.2.2.2).trans bu.2.2.1.symm)

theorem positive_public {start other s t : CPU} (same : SamePublic start other)
    (pc : s.pc = t.pc) (left : Running start s) (right : Running other t) :
    observations positiveArgs s ++ loopObservations copyCycle 72 (execute positiveArgs s) =
      observations positiveArgs t ++ loopObservations copyCycle 72 (execute positiveArgs t) := by
  have dst := left.pointers.dst.trans (same.result.trans right.pointers.dst.symm)
  have src := left.pointers.src.trans (same.operand.trans right.pointers.src.symm)
  have header : observations positiveArgs s = observations positiveArgs t := by
    change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 2], [Access.fetch (s.pc + 2#64 + 2#64) 4]] = _
    rw [pc]
    rfl
  have pair := copy_public 72 (s := execute positiveArgs s) (t := execute positiveArgs t)
    (by rw [positiveArgs_effect s, positiveArgs_effect t]; simp [CPU.advance, CPU.put, pc])
    (by rw [positiveArgs_effect s, positiveArgs_effect t]; simp (config := {decide := true}) [reg_put, reg_advance, src])
    (by rw [positiveArgs_effect s, positiveArgs_effect t]; simp (config := {decide := true}) [reg_put, reg_advance, dst])
    (by rw [positiveArgs_effect s, positiveArgs_effect t]; simp (config := {decide := true}) [reg_put])
  exact congrArg₂ List.append header pair.1

theorem zero_public {start other s t : CPU} (same : SamePublic start other)
    (pc : s.pc = t.pc) (left : Running start s) (right : Running other t) :
    zeroSeedObservations s = zeroSeedObservations t := by
  have dst := left.pointers.dst.trans (same.result.trans right.pointers.dst.symm)
  have header : observations zeroArgs s = observations zeroArgs t := by
    change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4],
      [Access.fetch (s.pc + 4#64 + 4#64) 4], [Access.fetch (s.pc + 4#64 + 4#64 + 4#64) 2],
      [Access.fetch (s.pc + 4#64 + 4#64 + 4#64 + 2#64) 2]] = _
    rw [pc]
    rfl
  let first := execute zeroArgs s
  let second := execute zeroArgs t
  have a := zeroArgs_effect s
  have b := zeroArgs_effect t
  have copy := copy_public 6 (s := first) (t := second)
    (by change (execute zeroArgs s).pc = (execute zeroArgs t).pc; rw [a.2.2.2.2.2.2, b.2.2.2.2.2.2, pc])
    (by change (execute zeroArgs s).reg 29#5 = (execute zeroArgs t).reg 29#5; rw [a.1, b.1, pc])
    (by change (execute zeroArgs s).reg 30#5 = (execute zeroArgs t).reg 30#5; rw [a.2.1, b.2.1, dst])
    (by change (execute zeroArgs s).reg 7 = (execute zeroArgs t).reg 7; rw [a.2.2.1, b.2.2.1])
  let u := loop copyCycle 6 first
  let v := loop copyCycle 6 second
  have reg : u.reg 9#5 = v.reg 9#5 := by
    change (loop copyCycle 6 first).reg 9#5 = (loop copyCycle 6 second).reg 9#5
    rw [copy_loop_reg first _ _ (by decide) (by decide) (by decide) (by decide),
      copy_loop_reg second _ _ (by decide) (by decide) (by decide) (by decide),
      show first.reg 9#5 = s.reg 9#5 from a.2.2.2.2.1,
      show second.reg 9#5 = t.reg 9#5 from b.2.2.2.2.1, dst]
  have tail : observations zeroTailArgs u = observations zeroTailArgs v := by
    change [[Access.fetch u.pc 4], [Access.fetch (u.pc + 4#64) 4]] = _
    rw [show u.pc = v.pc from copy.2.1]
    rfl
  have prepA := zeroTail_effect u
  have prepB := zeroTail_effect v
  have zero := zeros_public 66 (s := execute zeroTailArgs u) (t := execute zeroTailArgs v)
    (by rw [prepA.2.2.2.2, prepB.2.2.2.2, show u.pc = v.pc from copy.2.1])
    (by rw [prepA.1, prepB.1, reg])
    (by rw [show (execute zeroTailArgs u).reg 7#5 = 66#64 from prepA.2.1,
        show (execute zeroTailArgs v).reg 7#5 = 66#64 from prepB.2.1])
  exact congrArg₂ List.append header (congrArg₂ List.append copy.1 (congrArg₂ List.append tail zero.1))

end Crypto.BlsFp12CyclotomicPow.RISCV64
