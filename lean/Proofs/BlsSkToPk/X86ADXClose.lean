import Proofs.BlsSkToPk.X86Lengths
import Proofs.BlsSkToPk.X86ADXDelivered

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

structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  decision : status (key s) = status (key t)

def instructionBound := traceBound + BlsG1Compress.X86_64.ADX.instructionBound + 123

variable {base : Val} {s t x y : Cpu} {a b : Authority}

abbrev Valid (base : Val) (a : Authority) (s : Cpu) := Resources base (authority base s a) s
abbrev Path (base : Val) (a : Authority) (s : Cpu) :=
  LinkedReplay (family base (index base s)) (authority base s a) s

theorem close {e} (r : Valid base a s) (run : Path base a s e t) (h : Exit base s t) :
    Path base a s (e ++ parentTrace restore t) (execute restore t) ∧ Result s (execute restore t) := by
  have k := r.mul.start
  have code := run.keeps_code ⟨k.rights.code,k.rights.separate⟩ k.code
  have link : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply Crypto.BlsG1Double.Standard.X86_64.read64_agree
    intro j
    have mem := caller_region_contains_offset _ r.linkValid j.val j.isLt
    have shared : (scopeAt base s).shared _ := .inr (.inr (.inr mem))
    apply run.keeps_unwritable
    intro w
    exact w.2.elim (fun p => r.stackAway _ p shared) (fun p => r.outputAway _ p (.inl shared))
  obtain ⟨q,z⟩ := finish k h (ready k h r.returnPC link) r.linkValid r.linkRead code
  exact ⟨run.append (q.accelerated _),z⟩

theorem close_pair {e} (r : Valid base a s) (w : Valid base b t)
    (same : SamePublic s t) (p : Path base a s e x) (q : Path base b t e y)
    (h : Exit base s x) (k : Exit base t y) (bound : e.length+8 ≤ instructionBound) :
    ∃ u v, ∃ f : List Event, Path base a s f u ∧ Path base b t f v ∧
      f.length ≤ instructionBound ∧ Result s u ∧ Result t v := by
  obtain ⟨a₁,a₂⟩ := close r p h
  obtain ⟨b₁,b₂⟩ := close w q k
  have sp : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,same.stack]
  rw [← restore_public x y h.live k.live (h.pc.trans k.pc.symm) (by rw [h.stack,k.stack,sp])] at b₁
  exact ⟨_,_,_,a₁,b₁,by rw [List.length_append,restore_length];exact bound,a₂,b₂⟩

theorem success_path {e} (r : Valid base a s) (run : Path base a s e t)
    (pos : t.rip = base+328#64) (live : t.ms = none) :
    Path base a s (e ++ parentTrace success t) (execute success t) := by
  have k := r.mul.start
  have code := run.keeps_code ⟨k.rights.code,k.rights.separate⟩ k.code
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := fragments
  have q := fragment_replay ok pos code k.rights (success_grants _ _) (success_effect t live).2.2.2.2
  exact run.append ((Both.main q).accelerated _)

theorem to_compress_pair (r : Valid base a s) (w : Valid base b t) (same : SamePublic s t)
    (ok : accepted (key s) = true) (ok' : accepted (key t) = true) :
    ∃ u v, ∃ e : List Event, Path base a s e u ∧ Path base b t e v ∧
      AtCompress base s u ∧ AtCompress base t v ∧ e.length = 111 + traceBound + 3 := by
  obtain ⟨p,h⟩ := prefix_run r.mul.start ok
  obtain ⟨q,k⟩ := prefix_run w.mul.start ok'
  obtain ⟨x,y,e,len,px,qy,v,z⟩ := mul_pair r.mul w.mul h k same.stack
  have m := multiplied r.mul.start h v
  have n := multiplied w.mul.start k z
  have path : Path base a s (prefixTrace base s ++ e) x := (p.accelerated _).append (px _)
  have path' : Path base b t (prefixTrace base t ++ e) y := (q.accelerated _).append (qy _)
  have l := r.mul.start
  have f := w.mul.start
  obtain ⟨c,hc⟩ := to_compress l m (path.keeps_code ⟨l.rights.code,l.rights.separate⟩ l.code) r.compressTarget
  obtain ⟨d,hd⟩ := to_compress f n (path'.keeps_code ⟨f.rights.code,f.rights.separate⟩ f.code) w.compressTarget
  have other := path'.append (d.accelerated _)
  rw [← prefix_public l f ok ok' same.stack same.input,← compress_public m n same.stack] at other
  refine ⟨_,_,_,path.append (c.accelerated _),other,hc,hd,?_⟩
  rw [List.length_append,List.length_append,prefix_length base s ok,len,compress_length]

end Crypto.BlsSkToPk.X86_64.ADX
