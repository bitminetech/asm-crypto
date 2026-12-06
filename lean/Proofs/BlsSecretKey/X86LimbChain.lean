import Proofs.BlsSecretKey.X86Compare
import Proofs.BlsSecretKey.X86Loaded

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.Poly1305.X86_64 (move move_effect)

def poolWords (s : Cpu) (base : Val) : Words :=
  let src := poolAddress base
  ⟨s.mem.readSize .q src, s.mem.readSize .q (src + 8), s.mem.readSize .q (src + 16),
    s.mem.readSize .q (src + 24)⟩

private def moveCompare (src : GPR) (limb site : Nat) : List Instr :=
  [move .r10 src, compareLimb .sbb .r10 limb site]

private theorem move_compare (s : Cpu) (base : Val) (src : GPR) (limb site : Nat)
    (live : s.ms = none) (position : s.rip + 3#64 = base + BitVec.ofNat 64 site)
    (offset : BitVec.ofNat 64 site + 7#64 + BitVec.ofInt 64 (modulusOffset + limb - (site + 7)) =
      BitVec.ofInt 64 modulusOffset + BitVec.ofNat 64 limb) :
    let out := execute (moveCompare src limb site) s
    out.flags.cf =
      (subWord (s.regs.get src) (s.mem.readSize .q (poolAddress base + BitVec.ofNat 64 limb)) s.flags.cf).2 ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 10#64 ∧
    ∀ r ≠ .r10, out.regs.get r = s.regs.get r := by
  let m := step (move .r10 src) s
  have moved : m = _ := move_effect s .r10 src live
  have answer := next_compare m base limb site (by rw [moved]; exact live) (by rw [moved]; exact position) offset
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, answer.memory.trans (by rw [moved]), answer.live.trans (by rw [moved]; exact live), ?_, ?_⟩
  · change (step (compareLimb .sbb .r10 limb site) m).flags.cf = _
    simpa only [moved, Regs.get_set_same] using answer.carry
  · rw [show (execute (moveCompare src limb site) s).rip = m.rip + 7#64 from answer.pc, moved]
    simp only [BitVec.add_assoc]
    rfl
  · intro r different
    exact (answer.kept r different).trans (by rw [moved]; simp [Regs.get_set_ne, Ne.symm different])

structure Compared (s out : Cpu) (base : Val) : Prop where
  carry : out.flags.cf = (subLimbs (keyRegisters s) (poolWords s base)).2
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = base + 0x4c#64
  kept : ∀ r ≠ .r10, out.regs.get r = s.regs.get r

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem compared (s : Cpu) (base : Val) (position : s.rip = base + 0x27#64) (live : s.ms = none) :
    Compared s (execute compare s) base := by
  let a := step (compareLimb .cmp .rax 0 0x27) s
  let b := execute (moveCompare .rcx 8 0x31) a
  let c := execute (moveCompare .rdx 16 0x3b) b
  let d := execute (moveCompare .r8 24 0x45) c
  have first : Comparison s a _ := first_compare s base position live
  have aPC : a.rip = base + 0x2e#64 := by rw [first.pc, position, BitVec.add_assoc]; rfl
  obtain ⟨carryB, memB, liveB, pcB, keptB⟩ :=
    move_compare a base .rcx 8 0x31 (first.live.trans live)
      (by rw [aPC, BitVec.add_assoc]; rfl) (by decide +kernel)
  have bPC : b.rip = base + 0x38#64 := by
    change b.rip = _ at pcB
    rw [pcB, aPC, BitVec.add_assoc]
    rfl
  obtain ⟨carryC, memC, liveC, pcC, keptC⟩ :=
    move_compare b base .rdx 16 0x3b liveB
      (by rw [bPC, BitVec.add_assoc]; rfl) (by decide +kernel)
  have cPC : c.rip = base + 0x42#64 := by
    change c.rip = _ at pcC
    rw [pcC, bPC, BitVec.add_assoc]
    rfl
  obtain ⟨carryD, memD, liveD, pcD, keptD⟩ :=
    move_compare c base .r8 24 0x45 liveC
      (by rw [cPC, BitVec.add_assoc]; rfl) (by decide +kernel)
  have bFrame (r : GPR) (diff : r ≠ .r10) : b.regs.get r = s.regs.get r :=
    (keptB r diff).trans (first.kept r diff)
  have cFrame (r : GPR) (diff : r ≠ .r10) : c.regs.get r = s.regs.get r :=
    (keptC r diff).trans (bFrame r diff)
  change Compared s d base
  refine ⟨?_, memD.trans (memC.trans (memB.trans first.memory)), liveD, ?_,
    fun r diff => (keptD r diff).trans (cFrame r diff)⟩
  · change b.flags.cf = _ at carryB
    change c.flags.cf = _ at carryC
    change d.flags.cf = _ at carryD
    have cx := first.kept .rcx (by decide)
    have dx := bFrame .rdx (by decide)
    have high := cFrame .r8 (by decide)
    rw [carryD, carryC, carryB, first.carry, cx, dx, high]
    change b.mem = _ at memB
    change c.mem = _ at memC
    rw [memC, memB, first.memory]
    rfl
  · change d.rip = _ at pcD
    rw [pcD, cPC, BitVec.add_assoc]
    rfl

end Crypto.BlsSecretKey.X86_64
