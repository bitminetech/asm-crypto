import Proofs.BlsMillerDouble.X86Code
import Proofs.BlsMillerDouble.Segments
import Proofs.BlsG2Double.X86Select

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Crypto.BlsMillerDouble.X86_64

open X86
open Crypto.BlsG2Double.X86_64 (zeroTest zero_flag scan_effect zero_split scanned)
open Crypto.BlsMiller (Layout Inputs)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def tested (cpu : Cpu) := execute zeroTest cpu

variable [BlsG2Double.X86_64.FeatureProfile]

theorem test_value (cpu : Cpu) (live : cpu.ms = none) {l : Layout} (p : Pointers l cpu)
    {m : Arm64.Memory} (h : Inputs l m)
    (z : readFp2 (byteView cpu.mem) (l.t + 192#64) = readFp2 m (l.t + 192#64)) :
    (tested cpu).flags.zf = infinity l m := by
  have view (a : Val) : readLimbs cpu.mem a = readWords (byteView cpu.mem) a := by
    simp only [readLimbs, readWords, byteView_read64]
    rfl
  rw [tested, zero_flag cpu live, p.point, view, view]
  rw [show (240#64 : Val) = 192#64 + 48#64 from rfl, ← BitVec.add_assoc, infinity, h.infinity]
  rw [← z]
  rfl

theorem test_frame (s : Cpu) (live : s.ms = none) {l : Layout} (p : Pointers l s) :
    Pointers l (tested s) ∧ (tested s).ms = none ∧
      (tested s).rip = s.rip + 96#64 ∧ (tested s).mem = s.mem := by
  have scan := scan_effect s live
  have effect : tested s = step BlsG2Double.X86_64.compare (scanned s) := by
    unfold tested
    rw [zero_split, execute_append]
    rfl
  rw [effect]
  unfold BlsG2Double.X86_64.compare
  rw [step_test_reg_reg (s := scanned s) (len := 3) .q .rax .rax (show Live (scanned s) from scan.live)]
  refine ⟨⟨(scan.kept .rbp (by decide) (by decide)).trans p.point,
    (scan.kept .r12 (by decide) (by decide)).trans p.affine,
    (scan.kept .r12 (by decide) (by decide)).trans p.scalar,
    (scan.kept .rbx (by decide) (by decide)).trans p.line,
    (scan.kept .r13 (by decide) (by decide)).trans p.work,
    (scan.kept .rsp (by decide) (by decide)).trans p.sp⟩, scan.live, ?_, scan.memory⟩
  rw [scan.pc, BitVec.add_assoc]
  rfl

theorem route (cpu : Cpu) (live : cpu.ms = none) {l : Layout} (p : Pointers l cpu)
    {m : Arm64.Memory} (h : Inputs l m)
    (z : readFp2 (byteView cpu.mem) (l.t + 192#64) = readFp2 m (l.t + 192#64))
    {base : Val} (pc : cpu.rip = base + 343#64) (target : X86.canonical (base + 963#64) = true) :
    let t := step skip (tested cpu)
    t.rip = base + (if infinity l m then 963#64 else 445#64) ∧ t.ms = none ∧ t.mem = cpu.mem := by
  obtain ⟨_, running, cursor, same⟩ := test_frame cpu live p
  have jump : (tested cpu).rip + 6#64 + 518#64 = base + 963#64 := by
    rw [cursor, pc]; simp [BitVec.add_assoc]
  dsimp only [skip]
  rw [step_jcc _ _ (show Live (tested cpu) from running) (by intro _; rwa [jump])]
  refine ⟨?_, running, same⟩
  change (if (tested cpu).flags.zf then (tested cpu).rip + 6#64 + 518#64 else (tested cpu).rip + 6#64) = _
  rw [test_value cpu live p h z, jump, cursor, pc]
  cases infinity l m <;> simp [BitVec.add_assoc]

#print axioms test_value
#print axioms test_frame
#print axioms route

end Crypto.BlsMillerDouble.X86_64
