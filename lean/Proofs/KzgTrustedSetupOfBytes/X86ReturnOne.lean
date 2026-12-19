import Proofs.KzgTrustedSetupOfBytes.X86SiteOne

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G1

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)


variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.X86_64
open Wrapper (target)

variable {e : List Event} {u : Cpu}

theorem written (p : Entry l base fast auth a) (j : Landed l base fast a s t c i) (w : c.width = 48) (run : ParseRun fast (target c fast base) auth t e u) :
    ItemEffect (c := c) l (stack a) i (memory s) (memory u) := by
  apply ItemEffect.prepend_link (n := memory t) _ p.inputs.room j.access j.outside
  apply p.inputs.item_effect (c := c) i (depth := 1368) (by change 1368 ≤ 1816;decide) (BlsHashToG2Point.X86_64.Stages.byte_retained _ _)
  intro x outside away
  have f : ¬(callerFrame t).Contains x := by rw [region_frame j];exact outside
  have g : ¬(callerOutput t).Contains x := by rw [region_out j w];exact away
  change some (none,u.mem.read x) = some (none,t.mem.read x)
  rw [run.frame x (fun z => z.elim f g)]

theorem decoded (p : Entry l base fast auth a) (h : AtCall l base a s c i) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 48) (answer : ParseAnswer t u) :
    Parsed v l.out (memory u) (c.position i) (u.regs.get .rax) := by
  have bytes := encoding p h j sz w
  refine Parsed.first (l := l) (i := i) w
    (answer.status.trans (congrArg BlsG1Uncompress.status bytes)) ?_
  intro q good
  have pt := answer.point q (by rw [bytes];exact good)
  rw [← j.output]
  exact pt

theorem back (p : Entry l base fast auth a) (h : AtCall l base a s c i) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 48)
    (run : ParseRun fast (target c fast base) auth t e u) (answer : ParseAnswer t u) :
    Back l base a u c i := by
  have r := answer.returned
  have g := h.progress.regs
  apply h.back p (r.pc.trans j.link) _ _ (written p j w run) (decoded p h j sz w answer)
  · refine ⟨r.key.trans (j.lagrange.trans g.lagrange),r.message.trans (j.monomial.trans g.monomial),
      r.signature.trans (j.second.trans g.second),r.work.trans (j.destination.trans g.output),?_,r.live⟩
    · rw [r.stack,j.sp]
      change (stack a).body - 8#64 + 8#64 = (stack a).body
      bv_omega
  · exact ⟨r.index.trans j.cursor.count,r.output.trans j.cursor.data⟩

#print axioms written
#print axioms decoded
#print axioms back

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G1
