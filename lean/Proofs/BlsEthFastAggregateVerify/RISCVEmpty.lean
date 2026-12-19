import Proofs.BlsEthFastAggregateVerify.RISCVEmptyReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : CPU}


open Empty
open Crypto.BlsFp2Sgn0.RISCV64 (execute_append)

def finishEmpty (s : CPU) := execute blockOps s

structure Published (s t : CPU) : Prop where
  result : t.mem = s.mem.write64 (s.reg 14#5)
    (if BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 12#5) =
      EthLib.Cryptography.Bls.Signatures.G2_POINT_AT_INFINITY then 1 else 0)
  pc : t.pc = s.pc + 128#64
  sp : t.reg 2#5 = s.reg 2#5
  fixed : BlsXmd.RISCV64.Plain s t

theorem empty_effect (s : CPU) : Published s (finishEmpty s) := by
  have h := prefix_effect s
  have r := scan_tail (prefixState s)
  have w := publish_effect (execute tailScan (prefixState s))
  have eq : finishEmpty s = emitted (execute tailScan (prefixState s)) := by
    rw [finishEmpty,blockOps,execute_append,execute_append]
    rfl
  rw [eq]
  have keep := h.2.2.2
  constructor
  · rw [w.1,r.value,r.header,r.memory,r.output,h.1,h.2.2.1,keep 14#5 (by decide) (by decide),
      keep 12#5 (by decide) (by decide)]
    simp only [riscv_zero]
  · rw [w.2.1,r.pc,h.2.1,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · exact (w.2.2 _ (by decide)).trans (r.stack.trans (keep _ (by decide) (by decide)))
  · exact ⟨(w.2.2 _ (by decide)).trans (r.gp.trans (keep _ (by decide) (by decide))),
      (w.2.2 _ (by decide)).trans (r.tp.trans (keep _ (by decide) (by decide)))⟩

attribute [local irreducible] start checked screen finishEmpty

theorem Entry.empty_pc (p : Entry l msg dst base a) (fit : l.fits) (z : l.keys.count = 0) :
    (screen a).pc = base + 90#64 := by rw [p.screen_pc fit,if_pos z]

theorem Entry.published (p : Entry l msg dst base a) :
    memory (finishEmpty (screen a)) =
      (memory (screen a)).write64 l.output (infinityVerdict l (stack a) (memory (screen a))) := by
  rw [memory,(empty_effect _).result,p.screen_regs.output,p.screen_regs.signature]
  rfl

theorem Entry.empty_ready (p : Entry l msg dst base a) (fit : l.fits) (z : l.keys.count = 0) :
    Ready l base .empty a (finishEmpty (screen a)) := by
  have w := empty_effect (screen a)
  refine ⟨?_,w.sp.trans p.screen_stack,?_,?_,p.screen_fixed.trans w.fixed⟩
  · rw [w.pc,p.empty_pc fit z,BitVec.add_assoc]
    rfl
  · rw [p.published]
    have keep : memory (start a) = memory (screen a) := by unfold screen checked; rfl
    rw [keep]
    exact fun t hit => BlsPairingCheck.outside_store _ _ p.inputs.valid.output t
      (fun h => p.inputs.out t ⟨Stack.local_in p.inputs.room t hit,h⟩)
  · rw [p.published]
    exact p.frame_screen.empty p.inputs fit z

theorem Entry.empty_run (p : Entry l msg dst base a) (fit : l.fits) (z : l.keys.count = 0) :
    Replay base (screen a) (blockLog (base+90#64) l.signature l.output) (finishEmpty (screen a)) := by
  have pc := p.empty_pc fit z
  have e := p.frame_screen.effect l
  have grants : Crypto.AES128CTR.RISCV64.DataGrants blockOps (screen a) := by
    apply block_access
    · intro i w fit align
      rw [p.screen_regs.signature]
      exact retained_access p.frame_screen.access _ (p.sigRead i w fit align)
    · rw [p.screen_regs.output]
      exact retained_access p.frame_screen.access _ p.publish
  have path := fragment_replay block_checked pc (p.image _ e) (p.code _ e) grants
  rw [block_events,pc,p.screen_regs.signature,p.screen_regs.output] at path
  unfold finishEmpty
  exact path

theorem Entry.empty_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.fits) (z : l.keys.count = 0) (sp : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e = 53 ∧ Replay base a e (finishEmpty (screen a)) ∧
      Replay base b e (finishEmpty (screen b)) := by
  obtain ⟨e,n,r,t⟩ := p.screen_pair q fit sp
  refine ⟨_,?_,r.append (p.empty_run fit z),t.append (q.empty_run fit z)⟩
  rw [List.length_append,n]
  rfl

#print axioms empty_effect
#print axioms Entry.empty_pc
#print axioms Entry.published
#print axioms Entry.empty_ready
#print axioms Entry.empty_run
#print axioms Entry.empty_pair

end Crypto.BlsEthFastAggregateVerify.RISCV64.Stages
