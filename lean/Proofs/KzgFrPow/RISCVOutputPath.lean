import Proofs.KzgFrPow.RISCVCopyPath
import Proofs.KzgFrPow.RISCVSetup

set_option maxRecDepth 8192

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse.RISCV64 (copyIterations copy_iterations_reach copy_at_addresses)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)

private def copyCounter : Op := scalar (.addi 7 0 4#64) 2

def outputSetup : List Op :=
  [scalar (.add 29#5 0#5 2#5) 2, scalar (.add 30#5 0#5 9#5) 2, copyCounter]

def outputCursors (s : CPU) := run outputSetup s
def copiedOutput (s : CPU) := copyIterations 4 (outputCursors s)
def outputEvents (s : CPU) : List (List Access) :=
  observations outputSetup s ++ copyEvents 4 (outputCursors s)

theorem output_setup_checked : checkFragment .power 0xce outputSetup = true := by decide +kernel

theorem output_cursors_effect (s : CPU) :
    let out := run outputSetup s
    out.pc = s.pc + 6#64 ∧ out.reg 29#5 = s.reg 2#5 ∧ out.reg 30#5 = s.reg 9#5 ∧
      out.reg 7#5 = 4#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [outputSetup, copyCounter, run, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

theorem output_path {base : Addr} {s : CPU} (pc : s.pc = base + 0xce#64)
    (code : LinkedCodeLoaded base s.mem) (exec : CodeGrants Routine.power.bytes (Routine.power.address base) s)
    (read : ∀ i : Fin 4, (Access.read (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (write : ∀ i : Fin 4, (Access.write (s.reg 9#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true) :
    LinkedReplay base s (outputEvents s) (copiedOutput s) ∧
      (copiedOutput s).pc = base + 0xe6#64 := by
  let u := outputCursors s
  obtain ⟨readyPC, src, target, count, _, same⟩ := output_cursors_effect s
  have setup := fragment_replay output_setup_checked pc code exec (show DataGrants outputSetup s from ⟨rfl, rfl, rfl, trivial⟩)
  have atCopy : u.pc = base + BitVec.ofNat 64 CopySite.output.offset := by
    rw [show u.pc = _ from readyPC, pc, BitVec.add_assoc]
    rfl
  have source (i : Nat) (fit : i < 4) :
      (Access.read (u.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted u.mem = true := by
    rw [show u.reg 29#5 = _ from src, show u.mem = _ from same]
    exact read ⟨i, fit⟩
  have dest (i : Nat) (fit : i < 4) :
      (Access.write (u.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted u.mem = true := by
    rw [show u.reg 30#5 = _ from target, show u.mem = _ from same]
    exact write ⟨i, fit⟩
  have copy := CopySite.output.iterations atCopy count (by decide) (setup.keeps_code code) (setup.keeps_exec exec) source dest
  have ended := (copy_iterations_reach (n := 4) u (by decide) (by decide) count).1
  refine ⟨setup.append copy, ?_⟩
  change (copyIterations 4 u).pc = _
  rw [ended, atCopy, BitVec.add_assoc]
  rfl

theorem output_memory (s : CPU) (source : (copyRegion (s.reg 2#5) 4).Valid)
    (dest : (copyRegion (s.reg 9#5) 4).Valid)
    (apart : (copyRegion (s.reg 2#5) 4).Disjoint (copyRegion (s.reg 9#5) 4)) :
    (copiedOutput s).mem = writeWords s.mem (s.reg 9#5)
      (fun i => s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i))) 4 := by
  let u := outputCursors s
  obtain ⟨_, src, target, _, _, same⟩ := output_cursors_effect s
  have source' : (copyRegion (u.reg 29#5) 4).Valid := by rwa [show u.reg 29#5 = _ from src]
  have dest' : (copyRegion (u.reg 30#5) 4).Valid := by rwa [show u.reg 30#5 = _ from target]
  have apart' : (copyRegion (u.reg 29#5) 4).Disjoint (copyRegion (u.reg 30#5) 4) := by
    rwa [show u.reg 29#5 = _ from src, show u.reg 30#5 = _ from target]
  change (copyIterations 4 u).mem = _
  rw [copy_at_addresses 4 u source' dest' apart', show u.reg 29#5 = _ from src, show u.reg 30#5 = _ from target,
    show u.mem = _ from same]

end Crypto.Kzg.FrPow.RISCV64
