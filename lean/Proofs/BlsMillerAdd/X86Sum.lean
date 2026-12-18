import Proofs.BlsMillerAdd.X86Code
import Proofs.BlsMillerAdd.Staging
import Proofs.BlsG2Add.X86Resources

set_option autoImplicit false
set_option maxRecDepth 17000
namespace Crypto.BlsMillerAdd.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsFp12Conjugate (slice)

def sumEntry (adx : Bool) (s : Cpu) := step (sumCall adx) (execute sumArgs s)

theorem sum_entry (adx : Bool) (base : Val) (s initial : Cpu) (live : s.ms = none)
    (p : Pointers (locations initial) s) (pc : s.rip = base + 470#64)
    (receiver : canonical (base + BitVec.ofInt 64 (sumDelta adx)) = true) :
    let t := sumEntry adx s
    let l := locations initial
    let a := BlsG2Add.X86_64.layout t
    t.rip = base + BitVec.ofInt 64 (sumDelta adx) ∧ t.ms = none ∧
    a.first = l.work + 288#64 ∧ a.second = l.work ∧ a.destination = l.t ∧
    t.mem = s.mem.writeSize .q (l.work - 8#64) (base + 489#64) ∧
    BlsG2Add.X86_64.stackRegion t = slice l.spill 0 1976 ∧
    BlsG2Add.X86_64.linkRegion t = slice l.spill 1976 8 := by
  let u := execute sumArgs s
  have entered : u.ms = none ∧ u.rip = base + 484#64 ∧
      u.regs.get .rdi = (locations initial).work + 288#64 ∧
      u.regs.get .rsi = (locations initial).work ∧ u.regs.get .rdx = (locations initial).t ∧
      u.regs.get .rsp = (locations initial).work ∧ u.mem = s.mem := by
    simp (config := {decide := true}) [u, execute, sumArgs, ptr, lea_reg, Regs.get_set_ne,
      Regs.get_set_same, live, pc, p.work, p.point, p.sp, BitVec.add_assoc]
  obtain ⟨running, here, tCopy, qCopy, tPtr, stack, memory⟩ := entered
  have jump : u.rip + 5#64 + BitVec.ofInt 64 (sumDelta adx - 489) =
      base + BitVec.ofInt 64 (sumDelta adx) := by
    rw [here]; cases adx <;> simp [sumDelta, Image.x86G2AddDelta, Image.x86ADXG2AddDelta, BitVec.add_assoc]
  have back : u.rip + 5#64 = base + 489#64 := by rw [here]; simp [BitVec.add_assoc]
  have safe : canonical (u.rip + 5#64 + BitVec.ofInt 64 (sumDelta adx - 489)) = true :=
    jump ▸ receiver
  dsimp only [sumEntry, sumCall]
  rw [step_call_rel (s := u) _ running safe]
  simp (config := {decide := true}) [BlsG2Add.X86_64.layout, BlsG2Add.X86_64.stackRegion,
    BlsG2Add.X86_64.linkRegion, Regs.get_set_same, Regs.get_set_ne, back, running, tCopy,
    qCopy, tPtr, stack, memory, slice]
  cases adx <;> simp [locations, BitVec.sub_eq_add_neg, BitVec.add_assoc, sumDelta,
    Image.x86G2AddDelta, Image.x86ADXG2AddDelta]

#print axioms sum_entry

end Crypto.BlsMillerAdd.X86_64
