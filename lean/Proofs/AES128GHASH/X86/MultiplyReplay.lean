import Proofs.AES128GHASH.X86.ArithmeticReplay

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)

private theorem latch_sites :
    decodeAt 0xc9 = some decrement ∧ 0xc9 + decrement.len ≤ byteLength imageBytes ∧
    decodeAt 0xcb = some repeatBranch ∧ 0xcb + repeatBranch.len ≤ byteLength imageBytes := by decide +kernel

private theorem replay_latch {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 0xc9#64) (image : loaded base s) (code : CodeAuthority imageBytes base authority)
    (live : s.ms = none) (direction : s.flags.df = false) :
    ∃ trace, Replay base authority s latch trace (execute latch s) := by
  let decreased := X86.step decrement s
  have lowers := decrement_step s live
  have middle : decreased.rip = base + 0xcb#64 := by
    have shifted : decreased.rip = s.rip + 2#64 := (congrArg Cpu.rip lowers).trans rfl
    rw [shifted, pc, BitVec.add_assoc]
    rfl
  have memory : decreased.mem = s.mem := (congrArg Cpu.mem lowers).trans rfl
  have running : decreased.ms = none := (congrArg Cpu.ms lowers).trans live
  have df : decreased.flags.df = false := (congrArg (fun cpu : Cpu => cpu.flags.df) lowers).trans direction
  have still : loaded base decreased := by unfold loaded; rw [memory]; exact image
  have first := fetch_loaded image pc (by decide) latch_sites.1
  have second := fetch_loaded still middle (by decide) latch_sites.2.2.1
  have allowedFirst : PermittedAccesses authority s decrement [] :=
    ⟨code_fetch_grant code pc latch_sites.2.1, fun _ never => (List.not_mem_nil never).elim⟩
  have allowedSecond : PermittedAccesses authority decreased repeatBranch [] :=
    ⟨code_fetch_grant code middle latch_sites.2.2.2, fun _ never => (List.not_mem_nil never).elim⟩
  have firstForm : LocalForm decrement := .common (.scalar ⟨.count false .d (.reg .rbx), rfl⟩)
  have secondForm : LocalForm repeatBranch := .common (.scalar ⟨.branch .ne (-70#64), rfl⟩)
  exact ⟨_, .step live direction first firstForm rfl allowedFirst
    (.step running df second secondForm rfl allowedSecond (.nil _))⟩

theorem body_keeps_direction (ops : List BodyInstruction) (s : Cpu) (alive : s.ms = none) :
    (run ops s).flags.df = s.flags.df := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have next : (X86.step op.encoded s).ms = none := (op.step_effect s alive).2.2.1
    exact (ih _ next).trans (body_direction op s alive)

def cycleCode : List Instr := bodyInstructions.map BodyInstruction.encoded ++ latch

theorem replay_cycle {base : Val} {s : Cpu} {authority : Authority} (pc : s.rip = base + 0x87#64)
    (image : loaded base s) (code : CodeAuthority imageBytes base authority)
    (live : s.ms = none) (direction : s.flags.df = false) :
    ∃ trace, Replay base authority s cycleCode trace (cycle s) ∧ (cycle s).flags.df = false := by
  let mid := run bodyInstructions s
  obtain ⟨_, body⟩ := replay_body pc image code live direction
  obtain ⟨_, mem, still, moved⟩ := body_effect s live
  have address : mid.rip = base + 0xc9#64 := by
    rw [show mid.rip = _ from moved, pc, BitVec.add_assoc]
    rfl
  have good : loaded base mid := by unfold loaded; rw [show mid.mem = _ from mem]; exact image
  have dir : mid.flags.df = false := (body_keeps_direction bodyInstructions s live).trans direction
  obtain ⟨_, loop⟩ := replay_latch address good code still dir
  have canonicalTarget : canonical (mid.rip - 66#64) = true := by
    have relative : mid.rip - 66#64 = s.rip := by rw [show mid.rip = _ from moved, BitVec.add_sub_cancel]
    rw [relative, pc]
    exact (code.code 0x87 (by decide +kernel)).1
  exact ⟨_, body.append loop, (latch_direction mid still canonicalTarget).trans dir⟩

def multiplicationCode : Nat → List Instr
  | 0 => []
  | n + 1 => multiplicationCode n ++ cycleCode

set_option maxRecDepth 8192 in
theorem replay_multiply {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 0x87#64) (image : loaded base s) (code : CodeAuthority imageBytes base authority)
    (live : s.ms = none) (direction : s.flags.df = false)
    (rounds : s.regs.get .rbx = 128#64) (empty : (values s.regs).sum = ⟨0, 0⟩)
    (n : Nat) (fit : n ≤ 128) :
    ∃ trace, Replay base authority s (multiplicationCode n) trace (multiply s n) ∧
      (multiply s n).flags.df = false := by
  have canon : canonical s.rip = true := by rw [pc]; exact (code.code 0x87 (by decide +kernel)).1
  induction n with
  | zero => exact ⟨[], .nil _, direction⟩
  | succ n ih =>
    let mid := multiply s n
    obtain ⟨events, done, dir⟩ := ih (by omega)
    obtain ⟨_, mem, working, moved, _⟩ := multiply_effect s live canon rounds empty n (by omega)
    have address : mid.rip = base + 0x87#64 := by simpa [show n ≠ 128 by omega, pc] using moved
    have held : loaded base mid := by unfold loaded; rw [show mid.mem = _ from mem]; exact image
    obtain ⟨more, turn, finalDirection⟩ := replay_cycle address held code working dir
    exact ⟨events ++ more, done.append turn, finalDirection⟩

#print axioms replay_multiply
end AES128GHASH.X86_64
