import Proofs.KzgFrInverse.RISCVCopyMemory
import Proofs.KzgFrPow.RISCVFragments

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Kzg.FrInverse.RISCV64 (copyLoop copyIterations copy_step_cursors copy_effect)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations Op)

inductive CopySite where
  | input | one | square | output

def CopySite.offset : CopySite → Nat
  | .input => 0x28
  | .one => 0x4a
  | .square => 0xb6
  | .output => 0xd4

set_option maxRecDepth 8192 in
theorem CopySite.checked (site : CopySite) :
    checkFragment .power site.offset copyLoop = true := by cases site <;> decide +kernel

def copyEvents : Nat → CPU → List (List Access)
  | 0, _ => []
  | n + 1, s => observations copyLoop s ++ copyEvents n (run copyLoop s)

private theorem copy_grants (s : CPU)
    (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (write : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants copyLoop s := by
  have first : (Access.read (s.reg 29#5 + 0#64) .double).permitted s.mem && true = true := by simpa using read
  have store : (Access.write (s.reg 30#5 + 0#64) .double).permitted s.mem && true = true := by simpa using write
  refine ⟨first, ?_, rfl, rfl, rfl, rfl, trivial⟩
  let u := (s.advance 4).put 28#5 (s.mem.read64 (s.reg 29#5 + 0#64))
  change (Access.write (u.reg 30#5 + 0#64) .double).permitted u.mem && true = true
  have stack : u.reg 30#5 = s.reg 30#5 := by
    change ((s.advance 4).put 28#5 _).reg 30#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (30#5 : Crypto.RISCV64.Reg) ≠ 28#5)]
    rfl
  rw [stack, show u.mem = s.mem from rfl]
  exact store

theorem CopySite.iterations (site : CopySite) {base : Addr} {s : CPU} {n : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (count : s.reg 7#5 = BitVec.ofNat 64 n) (bound : n < 2 ^ 64)
    (code : LinkedCodeLoaded base s.mem) (exec : CodeGrants Routine.power.bytes (Routine.power.address base) s)
    (source : ∀ i, i < n → (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (target : ∀ i, i < n → (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    LinkedReplay base s (copyEvents n s) (copyIterations n s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    have read : (Access.read (s.reg 29#5) .double).permitted s.mem = true := by
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using source 0 (by omega)
    have write : (Access.write (s.reg 30#5) .double).permitted s.mem = true := by
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using target 0 (by omega)
    have first := fragment_replay site.checked pc code exec (copy_grants s read write)
    cases n with
    | zero => simpa only [copyEvents, copyIterations, List.append_nil] using first
    | succ n =>
      let u := run copyLoop s
      have nonfinal : s.reg 7#5 ≠ 1#64 := by
        intro bad
        rw [count] at bad
        have take := congrArg BitVec.toNat bad
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at take
        change n + 1 + 1 = 1 at take
        omega
      have regs := copy_step_cursors s
      have effect : run copyLoop s = Crypto.Kzg.FrInverse.RISCV64.copiedStep s := by
        rw [← copy_effect]
        rfl
      have still : u.pc = s.pc := by
        change (run copyLoop s).pc = _
        rw [effect]
        change (if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc) = _
        rw [if_neg nonfinal]
      have countdown : u.reg 7#5 = BitVec.ofNat 64 (n + 1) := by
        change (run copyLoop s).reg 7#5 = _
        rw [effect, regs.2.2, count, BitVec.ofNat_add, BitVec.add_sub_cancel]
      have src : u.reg 29#5 = s.reg 29#5 + 8#64 := by
        change (run copyLoop s).reg 29#5 = _
        rw [effect]
        exact regs.1
      have dst : u.reg 30#5 = s.reg 30#5 + 8#64 := by
        change (run copyLoop s).reg 30#5 = _
        rw [effect]
        exact regs.2.1
      have nextAddr (p : Addr) (i : Nat) : p + 8#64 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) := by
        rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]
      have readRest (i : Nat) (within : i < n + 1) :
          (Access.read (u.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted u.mem = true := by
        rw [src, nextAddr]
        exact first.keeps_access _ (source (i + 1) (by omega))
      have writeRest (i : Nat) (within : i < n + 1) :
          (Access.write (u.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted u.mem = true := by
        rw [dst, nextAddr]
        exact first.keeps_access _ (target (i + 1) (by omega))
      exact first.append (ih (still.trans pc) countdown (by omega) (first.keeps_code code) (first.keeps_exec exec) readRest writeRest)

end Crypto.Kzg.FrPow.RISCV64
