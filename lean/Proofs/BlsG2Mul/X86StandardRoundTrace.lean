import Proofs.BlsG2Mul.X86StandardRound

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5100000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open EthLib.Cryptography.Bls (G1 G2)
variable [BlsG2Double.X86_64.FeatureProfile]

variable {base : Val} {c d : Invocation base} {s t u v : Cpu} {q r : G2} {i : Fin 256} {e f : Trace}

theorem select_count (s : Cpu) (n : Nat) : (selectTrace s n).length = n * selectRound.length := by
  induction n with
  | zero => simp [selectTrace]
  | succ n ih => simp only [selectTrace,List.length_append,parent_length,ih,Nat.succ_mul]

def selectionSteps := inspect.length + maskInstructions.length + 36 * selectRound.length
def roundSteps := (((doubleSteps + InitSite.round.steps) + selectionSteps) + addSteps .add) + latch.length

theorem RoundPath.length (h : RoundPath c s t i q e) : e.length = roundSteps := by
  obtain ⟨_,_,_,_,dbl,_,_,add,rfl⟩ := h.parts
  simp only [traceRound,List.length_append,parent_length,InitSite.length,preparedSelectorTrace,select_count,
    dbl.length,add.length,roundSteps,selectionSteps]

theorem LoopState.idx (a : LoopState c s (i.val+1) q) : s.regs.get .r12 = BitVec.ofNat 64 i.val := by
  rw [a.count,BitVec.ofNat_add,BitVec.add_sub_cancel]

attribute [local irreducible] preparedSelector InitSite.done

theorem RoundPath.events (a : RoundPath c s t i q e) (b : RoundPath d u v i r f)
    (same : Same c.cpu d.cpu) (ls : LoopState c s (i.val+1) q)
    (rs : LoopState d u (i.val+1) r) : e = f := by
  obtain ⟨w,x,_,_,ds,zs,cs,as',rfl⟩ := a.parts
  obtain ⟨y,z,_,_,dt,zt,ct,at',rfl⟩ := b.parts
  have de := ds.events dt same (ls.pc.trans rs.pc.symm) ls.toActive rs.toActive
  have ze := InitSite.round.events_public (s := w) (t := y) ⟨ds.active.live,dt.active.live,
    ds.pc.trans dt.pc.symm,ds.active.stack_eq dt.active same⟩
  have si := zs.counter.trans (ds.counter.trans (ls.idx (i := i)))
  have ti := zt.counter.trans (dt.counter.trans (rs.idx (i := i)))
  have ce : preparedSelectorTrace (InitSite.round.done w) = preparedSelectorTrace (InitSite.round.done y) :=
    prepared_trace_public _ _ i zs.pc zt.pc zs.active.live zt.active.live si ti zs.active.code zt.active.code
      ⟨c.access.code,c.wx⟩ ⟨d.access.code,d.wx⟩ (zs.active.scalarRead i) (zt.active.scalarRead i)
      c.selectPC zs.active.rights zt.active.rights (zs.active.stack_eq zt.active same)
      (zs.active.src.trans (same.src.trans zt.active.src.symm)) (zs.active.key.trans (same.key.trans zt.active.key.symm))
  have ae := as'.events at' same (cs.pc.trans ct.pc.symm) cs.active ct.active
  unfold traceRound
  rw [de,ze,ce,ae,latch_public (as'.pc.trans at'.pc.symm) as'.active.live at'.active.live]

#print axioms RoundPath.events
#print axioms RoundPath.length
end Crypto.BlsG2Mul.Standard.X86_64
