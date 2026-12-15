import Proofs.BlsSkToPk.RISCVStage

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view restricted_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
variable {base : Addr} {s t u : CPU}
open Crypto.BlsG1Compress.RISCV64 (Caller scope point clip SerialPath AmbientResult)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
local notation "BCFrame" => Crypto.BlsG1Compress.RISCV64.frame
local notation "BCOut" => Crypto.BlsG1Compress.RISCV64.output
local notation "BCEvents" => Crypto.BlsG1Compress.RISCV64.Events

open Crypto.BlsG1Mul.Standard.RISCV64 (traceCount)

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5
  decision : status (key s) = status (key t)

theorem before_length {e f : Events} (p : ParseRun s e) (len : f.length = traceCount) (x : CPU) :
    (prefixTrace s e ++ f ++ compressTrace x).length ≤ traceCount + 268 := by
  rw [List.length_append,List.length_append,len,compress_length,Nat.add_comm _ traceCount, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right (prefix_length p) 3) _

variable {a b : Call base}

theorem front_pair (ea : a.Environment) (eb : b.Environment) (same : SamePublic a.entry b.entry) :
    ∃ e m n x y, Front ea e m x ∧ Front eb e n y := by
  have r : Resources a.entry := a.resources
  have w : Resources b.entry := b.resources
  obtain ⟨e,p⟩ := parse_path r.start.parser r.start.rights r.start.save
  obtain ⟨f,q⟩ := parse_path w.start.parser w.start.rights w.start.save
  have dec := public_decision same.decision
  have eq := parse_public p q same.pc same.stack same.input dec
  subst f
  cases ok : accepted (key a.entry) with
  | false =>
    obtain ⟨m,x,h⟩ := rejected ea p ok
    obtain ⟨n,y,k⟩ := rejected eb q (dec.symm.trans ok)
    rw [same.pc] at h
    exact ⟨_,m,n,x,y,h,k⟩
  | true =>
    have ok' := dec.symm.trans ok
    obtain ⟨u,i⟩ := prefix_run r.start p ok
    obtain ⟨v,j⟩ := prefix_run w.start q ok'
    obtain ⟨x,y,g,len,mulA,mulB,xa,yb⟩ :=
      multiply_pair i j (caller r.start i u) (caller w.start j v) same.pc same.stack
    obtain ⟨l,hl⟩ := to_compress r.start i xa (u.append mulA)
    obtain ⟨k,hk⟩ := to_compress w.start j yb (v.append mulB)
    obtain ⟨m,c,h⟩ := stage ea ok ((u.append mulA).append l) hl (before_length p len x)
    obtain ⟨n,d,z⟩ := stage eb ok' ((v.append mulB).append k) hk (before_length q len y)
    have layout : layoutAt a.entry = layoutAt b.entry := by rw [layoutAt,layoutAt,same.stack]
    have args : BlsG1Compress.RISCV64.SamePublic c.cpu d.cpu := by
      refine ⟨by rw [h.ready.stack,z.ready.stack,layout],?_,?_,by rw [h.ready.link,z.ready.link,same.pc]⟩
      · change c.cpu.reg 10#5 = d.cpu.reg 10#5
        rw [h.ready.input,z.ready.input,layout]
      · exact h.ready.output.trans (same.output.trans z.ready.output.symm)
    obtain ⟨left,right,_,_,_,_,_,_,trace,al,br⟩ := child_pair (congrArg compressBase same.pc) c d args
    obtain ⟨m',x',l'⟩ := accept h al
    obtain ⟨n',y',k'⟩ := accept z br
    rw [prefix_public r.start w.start p q ok ok' same.pc same.stack,compress_public xa yb same.pc,trace] at l'
    exact ⟨_,m',n',x',y',l',k'⟩

theorem complete_pair (ea : a.Environment) (eb : b.Environment) (same : SamePublic a.cpu b.cpu) :
    ∃ e x y, Execution a ea e x ∧ Execution b eb e y ∧ e.length ≤ instructionBound ∧
      Result a x ∧ Rights a.cpu e := by
  have localSame : SamePublic a.entry b.entry :=
    ⟨same.pc,same.stack,same.input,same.output,same.link,by rw [entry_key,entry_key];exact same.decision⟩
  obtain ⟨e,m,n,x,y,h,k⟩ := front_pair ea eb localSame
  obtain ⟨u,run,bound,result,rights⟩ := finish h
  obtain ⟨v,run',_⟩ := finish k
  have eq := suffix_public (h.site.clipped a.resources) (k.site.clipped b.resources)
    localSame.pc localSame.stack (public_decision localSame.decision)
  rw [← eq] at run'
  exact ⟨_,u,v,run,run',bound,result,rights⟩

end Crypto.BlsSkToPk.RISCV64
