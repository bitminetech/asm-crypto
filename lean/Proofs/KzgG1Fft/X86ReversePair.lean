import Proofs.KzgFft.X86ReversalPair
import Proofs.KzgG1Fft.X86Transform

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
variable {c : Context} {s t : Cpu} {es : Events}


open Crypto.X86_64 (Event)
open Crypto.Baseline (Authority)
abbrev ReversePath (c : Context) (s : Cpu) :=
  Crypto.KzgBitReversal.X86_64.Replay Crypto.KzgBitReversal.x86Instructions (revAt c) c.auth s
    (Crypto.KzgBitReversal.X86_64.callCode c.req.k 144)

private theorem reversal_outside {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {s t : Cpu} {ops : List Instr} {es : List Event}
    (run : Crypto.KzgBitReversal.X86_64.Replay bytes base a s ops es t)
    (p : Val) (readonly : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form seen grants _ ih =>
    obtain ⟨effect,touch,memory,_⟩ := Crypto.KzgBitReversal.X86_64.local_memory_effect i s s.mem data form live seen (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨u,present,writes,witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 u present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)


theorem preserveReverse (h : Ready c s) (path : ReversePath c s es t) :
    Ready c t ∧ ∀ p, (view t).perm p = (view s).perm p := by
  refine ⟨⟨h.layout,?_,h.rights,h.read,h.write⟩,fun _ => rfl⟩
  intro i hi
  have e := reversal_outside path _ (h.rights.separate _ (h.rights.code i hi).2)
  exact (congrArg UInt8.ofBitVec e).trans (h.code i hi)
def reversalCost (k : Nat) := Crypto.KzgBitReversal.X86_64.stepBound k 144

theorem reverse_pair {d : Context} (same : Public c d)
    (a : Dispatched c s) (b : Dispatched d t) (r : ReversalImage c) (q : ReversalImage d) :
    ∃ u v events, ReversePath c s events u ∧ ReversePath d t events v ∧
      events.length ≤ reversalCost c.req.k ∧ StageEntry c u ∧ StageEntry d v := by
  have addr : revAt c = revAt d := by rw [revAt,revAt,same.base,same.adx]
  have state : s.regs.get .rdi = t.regs.get .rdi := by rw [a.state,b.state,same.req]
  have count : s.regs.get .rsi = t.regs.get .rsi := by rw [a.count,b.count,same.req]
  have stride : s.regs.get .rdx = t.regs.get .rdx := by rw [a.stride,b.stride,strideAt,strideAt,same.base,same.adx]
  have bits : c.req.k = d.req.k := congrArg Request.k same.req
  have stack : s.regs.get .rsp = t.regs.get .rsp := by rw [a.stack,b.stack,same.stack]
  obtain ⟨u,v,es,x,y,le,lft,rgt⟩ := Crypto.KzgBitReversal.X86_64.paired_at
    (a.invocation r) (b.invocation q) addr bits rfl state stack count stride
  have right : ReversePath d t es v := y
  obtain ⟨p,uPerm⟩ := preserveReverse a.ready x
  obtain ⟨q',vPerm⟩ := preserveReverse b.ready right
  exact ⟨u,v,es,x,right,le,a.resume r p uPerm lft,b.resume q q' vPerm rgt⟩

#print axioms reverse_pair

end Crypto.Kzg.G1Fft.X86_64
