import Proofs.BlsSkToPk.X86ADXClose

namespace Crypto.BlsSkToPk.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_length)
open Crypto.BlsG1Mul.Standard.X86_64.ADX (traceBound)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000


variable {base : Val} {s t : Cpu} {a b : Authority}

theorem accepted_pair (r : Valid base a s) (w : Valid base b t) (same : SamePublic s t)
    (ok : accepted (key s) = true) (ok' : accepted (key t) = true) :
    ∃ u v, ∃ f : List Event, Path base a s f u ∧ Path base b t f v ∧
      f.length ≤ instructionBound ∧ Result s u ∧ Result t v := by
  obtain ⟨x,y,e,p,q,h,k,cost⟩ := to_compress_pair r w same ok ok'
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,same.stack]
  have cond : BlsG1Compress.X86_64.ADX.SamePublic x y := by
    exact ⟨by change x.regs.get .rsp = y.regs.get .rsp;rw [h.stack,k.stack,low],
      by change x.regs.get .rdi = y.regs.get .rdi;rw [h.input,k.input,low],
      by change x.regs.get .rsi = y.regs.get .rsi;rw [h.output,k.output,same.output],h.link.trans k.link.symm⟩
  obtain ⟨u,v,g,len,px,qy,vx,vy,m,n⟩ := protected_pair (compressionCaller r h ok) (compressionCaller w k ok') cond
  have one := delivered r h ok vx m
  have two := delivered w k ok' vy n
  have pc : u.rip = base+328#64 := vx.returns.trans h.link
  have pc' : v.rip = base+328#64 := vy.returns.trans k.link
  have left := success_path r (p.append (reindex r h px)) pc vx.live
  have right := success_path w (q.append (reindex w k qy)) pc' vy.live
  rw [← success_public vx.live vy.live (pc.trans pc'.symm)] at right
  refine close_pair r w same left right one two ?_
  rw [List.length_append,List.length_append,cost,success_length,instructionBound]
  omega

theorem paired_serial (r : Valid base a s) (w : Valid base b t) (same : SamePublic s t) :
    ∃ u v, ∃ f : List Event, Path base a s f u ∧ Path base b t f v ∧
      f.length ≤ instructionBound ∧ Result s u ∧ Result t v := by
  have ok := public_decision same.decision
  cases test : accepted (key s) with
  | true => exact accepted_pair r w same test (ok.symm.trans test)
  | false =>
    have l := r.mul.start
    have f := w.mul.start
    obtain ⟨p,h⟩ := l.gate
    obtain ⟨q,k⟩ := f.gate
    have x := rejected l h test (fun p z u => r.outputAway p z (.inr u))
    have y := rejected f k (ok.symm.trans test) (fun p z u => w.outputAway p z (.inr u))
    have eq : decisionTrace base s = decisionTrace base t := by
      rw [decisionTrace,decisionTrace,parse_public base l.live f.live (l.pc.trans f.pc.symm) same.stack same.input ok]
    rw [← eq] at q
    apply close_pair r w same (p.accelerated _) (q.accelerated _) x y
    rw [decision_length,test,instructionBound]
    simp only [Bool.false_eq_true,if_false]
    omega

end Crypto.BlsSkToPk.X86_64.ADX
