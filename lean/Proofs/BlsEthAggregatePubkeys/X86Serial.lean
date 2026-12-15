import Proofs.BlsEthAggregatePubkeys.X86Delivered
import Proofs.BlsEthAggregatePubkeys.X86ADXDelivered

namespace Crypto.BlsEthAggregatePubkeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

variable {base : Val} {s t x y : Cpu} {a b : Authority}

theorem accepted_pair {e} (r : Valid false base a s) (w : Valid false base b t) (same : SamePublic s t)
    (ok : status (list s) = 0#64) (ok' : status (list t) = 0#64)
    (p : Replay false base a s e x) (q : Replay false base b t e y)
    (h : AtCompress base s x) (k : AtCompress base t y)
    (cost : e.length ≤ childBound false s + 15) :
    ∃ u v, ∃ f : List Event, Replay false base a s f u ∧ Replay false base b t f v ∧
      f.length ≤ instructionBound false s ∧ Result s u ∧ Result t v := by
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,same.stack]
  have cond : BlsG1Compress.X86_64.SamePublic x y := by
    exact ⟨by change x.regs.get .rsp = y.regs.get .rsp;rw [h.stack,k.stack,low],
      by change x.regs.get .rdi = y.regs.get .rdi;rw [h.input,k.input,low],
      by change x.regs.get .rsi = y.regs.get .rsi;rw [h.output,k.output,same.output],h.link.trans k.link.symm⟩
  obtain ⟨u,v,g,len,px,qy,vx,vy,m,n⟩ := protected_pair (compressionCaller r h) (compressionCaller w k) cond
  have one := delivered r h ok vx m
  have two := delivered w k ok' vy n
  have pc : u.rip = base+47#64 := vx.returns.trans h.link
  have pc' : v.rip = base+47#64 := vy.returns.trans k.link
  have left := success_path r (p.append (reindex r h px)) pc vx.live
  have right := success_path w (q.append (reindex w k qy)) pc' vy.live
  rw [← success_public vx.live vy.live (pc.trans pc'.symm)] at right
  refine close_pair r w same left right one two ?_
  rw [List.length_append,List.length_append,success_length,instructionBound,compressBound]
  omega

namespace ADX

theorem accepted_pair {e} (r : Valid true base a s) (w : Valid true base b t) (same : SamePublic s t)
    (ok : status (list s) = 0#64) (ok' : status (list t) = 0#64)
    (p : Replay true base a s e x) (q : Replay true base b t e y)
    (h : AtCompress base s x) (k : AtCompress base t y)
    (cost : e.length ≤ childBound true s + 15) :
    ∃ u v, ∃ f : List Event, Replay true base a s f u ∧ Replay true base b t f v ∧
      f.length ≤ instructionBound true s ∧ Result s u ∧ Result t v := by
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,same.stack]
  have cond : BlsG1Compress.X86_64.ADX.SamePublic x y := by
    exact ⟨by change x.regs.get .rsp = y.regs.get .rsp;rw [h.stack,k.stack,low],
      by change x.regs.get .rdi = y.regs.get .rdi;rw [h.input,k.input,low],
      by change x.regs.get .rsi = y.regs.get .rsi;rw [h.output,k.output,same.output],h.link.trans k.link.symm⟩
  obtain ⟨u,v,g,len,px,qy,vx,vy,m,n⟩ := protected_pair (compressionCaller r h) (compressionCaller w k) cond
  have one := delivered r h ok vx m
  have two := delivered w k ok' vy n
  have pc : u.rip = base+47#64 := vx.returns.trans h.link
  have pc' : v.rip = base+47#64 := vy.returns.trans k.link
  have left := success_path r (p.append (reindex r h px)) pc vx.live
  have right := success_path w (q.append (reindex w k qy)) pc' vy.live
  rw [← success_public vx.live vy.live (pc.trans pc'.symm)] at right
  refine close_pair r w same left right one two ?_
  rw [List.length_append,List.length_append,success_length,instructionBound,compressBound]
  omega

end ADX


theorem paired_serial {adx : Bool} (r : Valid adx base a s) (w : Valid adx base b t) (same : SamePublic s t) :
    ∃ u v, ∃ f : List Event, Replay adx base a s f u ∧ Replay adx base b t f v ∧
      f.length ≤ instructionBound adx s ∧ Result s u ∧ Result t v := by
  obtain ⟨e,x,y,p,q,h,k,n⟩ := decision r w same
  by_cases ok : status (list s) = 0#64
  · have ok' : status (list t) = 0#64 := by rw [← same.keys];exact ok
    have l : Passed base s x := ⟨k,ok⟩
    have m : Passed base t y := ⟨n,ok'⟩
    obtain ⟨a1,a2⟩ := to_compress r l (p.keeps_code ⟨r.rights.code,r.rights.separate⟩ r.code) r.compressTarget
    obtain ⟨b1,b2⟩ := to_compress w m (q.keeps_code ⟨w.rights.code,w.rights.separate⟩ w.code) w.compressTarget
    have left := p.append (embed_main a1)
    have right := q.append (embed_main b1)
    rw [← compress_public l m same.stack] at right
    have cost : (e ++ compressTrace x).length ≤ childBound adx s + 15 := by
      rw [List.length_append,compress_length];omega
    cases adx
    · exact accepted_pair r w same ok ok' left right a2 b2 cost
    · exact ADX.accepted_pair r w same ok ok' left right a2 b2 cost
  · have bad : status (list t) ≠ 0#64 := by rw [← same.keys];exact ok
    exact close_pair r w same p q (rejected r k ok) (rejected w n bad) (by rw [instructionBound];omega)

#print axioms paired_serial
end Crypto.BlsEthAggregatePubkeys.X86_64
