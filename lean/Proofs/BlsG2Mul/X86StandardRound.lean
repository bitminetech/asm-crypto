import Proofs.BlsG2Mul.X86StandardChoice
import Proofs.BlsG2Mul.X86StandardChildTrace

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5100000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open EthLib.Cryptography.Bls (G1 G2)
variable [BlsG2Double.X86_64.FeatureProfile]


variable {base : Val} {c : Invocation base} {s t : Cpu} {q : G2} {ev : Trace}

def loopPC (base : Val) (n : Nat) : Val := if n = 0 then base+755#64 else base+332#64

structure LoopState (c : Invocation base) (s : Cpu) (n : Nat) (q : G2) extends Active c s where
  pc : s.rip = loopPC base n
  count : s.regs.get .r12 = BitVec.ofNat 64 n - 1#64
  acc : Holds (byteView s.mem) (work c.cpu) q

def traceRound (b : Cpu) (e : Trace) (d : Cpu) (f : Trace) :=
  (((e ++ InitSite.round.events b) ++ preparedSelectorTrace (InitSite.round.done b)) ++ f) ++ parentTrace latch d

structure RoundPath (c : Invocation base) (s t : Cpu) (i : Fin 256) (q : G2) (ev : Trace) : Prop where
  path : Path c.cpu c.authority s ev t
  exit : LoopState c t i.val (round (inputScalar c.cpu) i.val (inputPoint c.cpu) q)
  parts : ∃ b d e f, DoubleStep c s b q e ∧ InitStep c .round b ∧
    Choice c (InitSite.round.done b) i ∧
    AddStep c .add (preparedSelector (InitSite.round.done b)) d q.double (pick c.cpu i) f ∧
    ev = traceRound b e d f

attribute [local irreducible] preparedSelector InitSite.done execute

theorem round_path (i : Fin 256) (entry : LoopState c s (i.val+1) q) :
    ∃ t ev, RoundPath c s t i q ev := by
  have count : s.regs.get .r12 = BitVec.ofNat 64 i.val := by
    rw [entry.count,BitVec.ofNat_add,BitVec.add_sub_cancel]
  have pc : s.rip = base+332#64 := entry.pc
  obtain ⟨b,e,dbl⟩ := entry.toActive.double pc entry.acc
  let m := InitSite.round.done b
  have z := dbl.active.initialize .round dbl.pc
  have idx : m.regs.get .r12 = BitVec.ofNat 64 i.val :=
    z.counter.trans (dbl.counter.trans count)
  have choice := z.active.choose i z.pc idx z.value
  have val : Holds (byteView (preparedSelector m).mem) (output c.cpu) q.double := by
    refine dbl.value.preserve (n := byteView (preparedSelector m).mem) c.outputValid ?_
    intro p hit
    have away : ¬(Slot.selected.region c.cpu).Contains p :=
      fun h => c.stackOutput p ⟨c.selected_inside p h,hit⟩
    exact (choice.frame p away).trans (z.frame p away)
  obtain ⟨d,f,add⟩ := choice.active.add .add (by decide) choice.pc val choice.value
  have dp : d.rip = base+745#64 := add.pc
  have di := add.counter.trans choice.counter
  obtain ⟨step,l⟩ := latch_replay d i ⟨dp,add.active.live,add.active.code,⟨c.access.code,c.wx⟩⟩ di c.loopPC
  have next : Active c (execute latch d) :=
    ⟨add.active.toCurrent.advance l.live (fun p _ => by rw [l.mem]),
      (l.stable _ (by decide)).trans add.active.sp,(l.stable _ (by decide)).trans add.active.res,
      (l.stable _ (by decide)).trans add.active.key,(l.stable _ (by decide)).trans add.active.src,
      fun p hit => by rw [l.mem]; exact add.active.slots p hit⟩
  refine ⟨execute latch d,traceRound b e d f,⟨(((dbl.run.append z.run).append choice.run).append add.run).append
    (Path.wrapper (c := c) step),⟨next,?_,l.counter,?_⟩,b,d,e,f,dbl,z,choice,add,rfl⟩⟩
  · rw [l.pc,loopPC]
    by_cases h : i.val = 0
    · simp [h]
    · rw [if_pos (by omega : 0 < i.val),if_neg h]
  · rw [l.mem]
    exact add.value

#print axioms round_path
end Crypto.BlsG2Mul.Standard.X86_64
