import Proofs.KzgFrPow.RISCVCopyPath
import Proofs.KzgFrPow.RISCVControlPath

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Kzg.FrInverse.RISCV64 (copyIterations copy_iterations_reach copy_iterations_keep copy_at_addresses)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants Op scalar observations)

def squareCursors : List Op :=
  [scalar (.addi 29 2 64) 4, scalar (.add 30 0 2) 2, scalar (.addi 7 0 4) 2]

def skipSquare : Op := scalar (.jump 28#64) 2

def squareReady (s : CPU) := run squareCursors s
def squareSelected (s : CPU) := copyIterations 4 (squareReady s)

set_option maxRecDepth 8192 in
theorem select_checked :
    checkFragment .power 0xae squareCursors = true ∧
      checkFragment .power 0xac [skipSquare] = true := by decide +kernel

theorem square_cursors (s : CPU) :
    (squareReady s).pc = s.pc + 8#64 ∧ (squareReady s).reg 29#5 = s.reg 2#5 + 64#64 ∧
      (squareReady s).reg 30#5 = s.reg 2#5 ∧ (squareReady s).reg 7#5 = 4#64 ∧
      (squareReady s).mem = s.mem := by
  simp (config := {decide := true}) [squareReady, squareCursors, run, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

def squareSelectionEvents (s : CPU) : List (List Access) :=
  observations squareCursors s ++ copyEvents 4 (squareReady s)

theorem select_square_path {base : Addr} {s : CPU} (pc : s.pc = base + 0xae#64)
    (code : LinkedCodeLoaded base s.mem) (exec : CodeGrants Routine.power.bytes (Routine.power.address base) s)
    (read : ∀ i : Fin 4, (Access.read (s.reg 2#5 + 64#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (write : ∀ i : Fin 4, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true) :
    LinkedReplay base s (squareSelectionEvents s) (squareSelected s) ∧
      (squareSelected s).pc = base + 0xc8#64 := by
  let u := squareReady s
  obtain ⟨readyPC, src, target, count, same⟩ := square_cursors s
  have setup := fragment_replay select_checked.1 pc code exec (show DataGrants squareCursors s from ⟨rfl, rfl, rfl, trivial⟩)
  have atCopy : u.pc = base + BitVec.ofNat 64 CopySite.square.offset := by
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
  have copy := CopySite.square.iterations atCopy count (by decide) (setup.keeps_code code) (setup.keeps_exec exec) source dest
  have ended := (copy_iterations_reach (n := 4) u (by decide) (by decide) count).1
  refine ⟨setup.append copy, ?_⟩
  change (copyIterations 4 u).pc = _
  rw [ended, atCopy, BitVec.add_assoc]
  rfl

theorem skip_square_path {base : Addr} {s : CPU} (pc : s.pc = base + 0xac#64)
    (code : LinkedCodeLoaded base s.mem) (exec : CodeGrants Routine.power.bytes (Routine.power.address base) s) :
    LinkedReplay base s (observations [skipSquare] s) (skipSquare.step s) ∧
      (skipSquare.step s).pc = base + 0xc8#64 := by
  refine ⟨fragment_replay select_checked.2 pc code exec ⟨rfl, trivial⟩, ?_⟩
  change s.pc + 28#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem square_selection_memory (s : CPU)
    (source : (copyRegion (s.reg 2#5 + 64#64) 4).Valid)
    (dest : (copyRegion (s.reg 2#5) 4).Valid)
    (apart : (copyRegion (s.reg 2#5 + 64#64) 4).Disjoint (copyRegion (s.reg 2#5) 4)) :
    (squareSelected s).mem = writeWords s.mem (s.reg 2#5)
      (fun i => s.mem.read64 (s.reg 2#5 + 64#64 + BitVec.ofNat 64 (8 * i))) 4 := by
  let u := squareReady s
  obtain ⟨_, src, target, _, same⟩ := square_cursors s
  have source' : (copyRegion (u.reg 29#5) 4).Valid := by rwa [show u.reg 29#5 = _ from src]
  have dest' : (copyRegion (u.reg 30#5) 4).Valid := by rwa [show u.reg 30#5 = _ from target]
  have apart' : (copyRegion (u.reg 29#5) 4).Disjoint (copyRegion (u.reg 30#5) 4) := by
    rwa [show u.reg 29#5 = _ from src, show u.reg 30#5 = _ from target]
  change (copyIterations 4 u).mem = _
  rw [copy_at_addresses 4 u source' dest' apart', show u.reg 29#5 = _ from src, show u.reg 30#5 = _ from target,
    show u.mem = _ from same]

theorem square_selection_keeps (s : CPU) (r : Reg) (a : r ≠ 28#5) (b : r ≠ 29#5)
    (c : r ≠ 30#5) (d : r ≠ 7#5) : (squareSelected s).reg r = s.reg r := by
  apply (copy_iterations_keep 4 (squareReady s) r a b c d).trans
  apply run_keeps_register
  have targets : squareCursors.map Op.registerTarget = [some 29#5, some 30#5, some 7#5] := by decide
  have preserved : (squareCursors.map Op.registerTarget).all (· != some r) = true := by
    rw [targets]
    simp [Ne.symm b, Ne.symm c, Ne.symm d]
  simpa only [List.all_map, Function.comp_def] using preserved

end Crypto.Kzg.FrPow.RISCV64
