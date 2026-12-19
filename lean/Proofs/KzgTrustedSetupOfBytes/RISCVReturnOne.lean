import Proofs.KzgTrustedSetupOfBytes.RISCVSiteOne

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G1

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)


variable {b : CPU}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64

variable {e : List (List Access)} {u : CPU}

theorem written (p : Entry l base a) (j : Landed l base a s t c i) (w : c.width = 48) (run : ParseRun (target c base) t e u) :
    ItemEffect (c := c) l (stack a) i (memory s) (memory u) := by
  apply ItemEffect.prepend_link (n := memory t) _ p.inputs.room j.access j.outside
  apply p.inputs.item_effect (c := c) i (depth := 1536) (by change 1536 ≤ 2032;decide) (⟨run.stable.permissions,run.stable.keeps_read⟩)
  intro x outside away
  have f : ¬(callerStack t).Contains x := by rw [region_frame j];exact outside
  have g : ¬(callerOutput t).Contains x := by rw [region_out j w];exact away
  exact run.frame x (fun z => z.elim f g)

theorem decoded (p : Entry l base a) (h : AtCall l base a s c i) (j : Landed l base a s t c i) (sz : Sized v) (w : c.width = 48) (answer : ParseAnswer t u) :
    Parsed v l.out (memory u) (c.position i) (u.reg 10) := by
  have bytes := encoding p h j sz w
  refine Parsed.first (l := l) (i := i) w
    (answer.status.trans (congrArg BlsG1Uncompress.status bytes)) ?_
  intro q good
  have pt := answer.point q (by rw [bytes];exact good)
  rw [← j.output]
  exact pt

theorem back (p : Entry l base a) (h : AtCall l base a s c i) (j : Landed l base a s t c i) (sz : Sized v) (w : c.width = 48)
    (run : ParseRun (target c base) t e u) (answer : ParseAnswer t u) :
    Back l base a u c i := by
  have r := answer.returned
  have g := h.progress.regs
  apply h.back p (r.pc.trans j.link) _ _ (written p j w run) (decoded p h j sz w answer)
  · refine ⟨r.key.trans (j.lagrange.trans g.lagrange),r.message.trans (j.monomial.trans g.monomial),
      r.signature.trans (j.second.trans g.second),r.work.trans (j.destination.trans g.output),?_,?_⟩
    · rw [r.stack,j.sp]
      change (stack a).body - 0#64 = (stack a).body
      bv_omega

    · exact ⟨(run.fixed 3 (by decide)).trans j.fixed.gp,(run.fixed 4 (by decide)).trans j.fixed.tp⟩
  · exact ⟨r.index.trans j.cursor.count,r.output.trans j.cursor.data,fun m => r.offset.trans (j.cursor.output m)⟩

#print axioms written
#print axioms decoded
#print axioms back

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G1
